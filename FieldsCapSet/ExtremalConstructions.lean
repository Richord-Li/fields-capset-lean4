/-
  FieldsCapSet/ExtremalConstructions.lean
  =======================================
  Exact Low-Dimensional Extremal Theory & High-Dimensional Galois Orbit Lower Bounds:
    1. Decidable Cap Set characterization (`isCapSetBool_iff`).
    2. Sharp extremal theorems:
       - `n = 1`: max Cap Set size = 2 (`capset_dim1_max` + witness `cap1_opt`).
       - `n = 2`: max Cap Set size = 4 (`capset_dim2_max` + witness `cap2_opt`).
       - `n = 3`: explicit algebraic 9-Cap `{(x, y, 2(x^2 + y^2))}` (`cap3_opt_isCapSet`).
       - `n = 4`: Pellegrino's 20-Cap via elliptic quadric `v₀² + v₁² + v₂v₃ = 0` (`cap4_20_isCapSet`).
    3. `n = 6`: Hill / Calderbank–Fishburn 112-Cap in `F_3^6` via the order-14 Galois operator `T6`
       on `F_{3^6} = F_3[x]/(x^6 + x + 2)` and 8 cyclotomic seeds (`cap6_112_isCapSet`),
       verified in pure kernel reduction using equivariant orbit reduction (`8 × 112 = 896` checks).
    4. Cartesian Product Theorem (`capset_product`) & Tensor Power Family (`capset_112_power_family`),
       yielding the Bidirectional Asymptotic Cap Set Sandwich Theorem (`capset_bidirectional_sandwich`).
-/
import FieldsCapSet.AsymptoticAndRoth

namespace FieldsCapSet

/-! ### Decidable Cap Set Criterion -/

def isNodupBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => (!decide (x ∈ xs)) && isNodupBool xs

theorem isNodupBool_iff {α : Type} [DecidableEq α] :
    ∀ (xs : List α), isNodupBool xs = true ↔ IsNodup xs
  | [] => ⟨fun _ => IsNodup.nil, fun _ => rfl⟩
  | x :: xs => by
    simp only [isNodupBool, Bool.and_eq_true]
    constructor
    · rintro ⟨hnotb, hrest⟩
      have hnot : x ∉ xs := by
        intro hm
        have hd : decide (x ∈ xs) = true := decide_eq_true hm
        rw [hd] at hnotb
        cases hnotb
      exact IsNodup.cons hnot ((isNodupBool_iff xs).mp hrest)
    · intro hnod_cons
      cases hnod_cons with
      | cons hnot hrest =>
        refine ⟨?_, (isNodupBool_iff xs).mpr hrest⟩
        cases hd : decide (x ∈ xs) with
        | false => rfl
        | true => exact False.elim (hnot (of_decide_eq_true hd))

/-- O(|A|^2) decidable test for `IsCapSet A`: duplicate-free, and for all `x ≠ y` in `A`,
    `-x - y ∉ A`. -/
def isCapSetBool {n : Nat} (A : List (Vec F3 n)) : Bool :=
  isNodupBool A &&
  A.all (fun x =>
    A.all (fun y =>
      decide (x = y ∨ vadd (vneg x) (vneg y) ∉ A)))

theorem neg_sum_eq_of_vsum_zero {n : Nat} {x y z : Vec F3 n}
    (h : vadd (vadd x y) z = vzero n) : z = vadd (vneg x) (vneg y) := by
  induction x with
  | nil => cases y; cases z; rfl
  | cons a xs ih =>
    cases y with
    | cons b ys =>
      cases z with
      | cons c zs =>
        simp only [vadd, vzero, vneg] at h ⊢
        rcases vec_cons_inj h with ⟨hhead, htail⟩
        have hc : c = (-a) + (-b) := by
          cases a <;> cases b <;> cases c <;> first | rfl | cases hhead
        rw [hc, ih htail]

theorem isCapSetBool_iff {n : Nat} (A : List (Vec F3 n)) :
    isCapSetBool A = true ↔ IsCapSet A := by
  simp only [isCapSetBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hnodb, hall⟩
    refine ⟨(isNodupBool_iff A).mp hnodb, ?_⟩
    intro x hx y hy z hz hsum
    have hz_eq : z = vadd (vneg x) (vneg y) := neg_sum_eq_of_vsum_zero hsum
    cases hall x hx y hy with
    | inl hxy =>
      subst hxy
      have hzx : z = x := eq_of_vsum_zero_left hsum
      exact ⟨rfl, hzx.symm⟩
    | inr hnotA =>
      rw [← hz_eq] at hnotA
      exact False.elim (hnotA hz)
  · rintro ⟨hnod, hcap⟩
    refine ⟨(isNodupBool_iff A).mpr hnod, ?_⟩
    intro x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · apply Or.inr
      intro hzA
      have hsum : vadd (vadd x y) (vadd (vneg x) (vneg y)) = vzero n := vadd_neg_third x y
      exact hxy (hcap x hx y hy _ hzA hsum).1

/-! ### Helper constructor for concrete vectors -/

abbrev v1 (a : F3) : Vec F3 1 := Vec.cons a Vec.nil
abbrev v2 (a b : F3) : Vec F3 2 := Vec.cons a (Vec.cons b Vec.nil)
abbrev v3 (a b c : F3) : Vec F3 3 := Vec.cons a (Vec.cons b (Vec.cons c Vec.nil))
abbrev v6 (a b c d e f : F3) : Vec F3 6 :=
  Vec.cons a (Vec.cons b (Vec.cons c (Vec.cons d (Vec.cons e (Vec.cons f Vec.nil)))))

/-! ### Sharp Low-Dimensional Extremal Results (`n = 1, 2`) and Explicit Caps (`n = 3, 4`) -/

def cap1_opt : List (Vec F3 1) := [v1 F3.z0, v1 F3.z1]

theorem cap1_opt_isCapSet : IsCapSet cap1_opt ∧ cap1_opt.length = 2 :=
  ⟨(isCapSetBool_iff cap1_opt).mp (by decide), rfl⟩

theorem capset_dim1_max (A : List (Vec F3 1)) (hA : IsCapSet A) : A.length ≤ 2 := by
  rcases hA with ⟨hnod, hcap⟩
  by_cases h0 : v1 F3.z0 ∈ A
  · by_cases h1 : v1 F3.z1 ∈ A
    · by_cases h2 : v1 F3.z2 ∈ A
      · -- All three elements in A contradicts 0 + 1 + 2 = 0!
        have hsum : vadd (vadd (v1 F3.z0) (v1 F3.z1)) (v1 F3.z2) = vzero 1 := rfl
        have heq := (hcap _ h0 _ h1 _ h2 hsum).1
        exact absurd (vec_cons_inj heq).1 (by decide)
      · have hsub : ∀ x, x ∈ A → x ∈ [v1 F3.z0, v1 F3.z1] := by
          intro x hx
          cases x with
          | cons a u0 =>
            cases u0
            cases a with
            | z0 => exact List.Mem.head _
            | z1 => exact List.Mem.tail _ (List.Mem.head _)
            | z2 => exact False.elim (h2 hx)
        exact nodup_length_le hnod hsub
    · have hsub : ∀ x, x ∈ A → x ∈ [v1 F3.z0, v1 F3.z2] := by
        intro x hx
        cases x with
        | cons a u0 =>
          cases u0
          cases a with
          | z0 => exact List.Mem.head _
          | z1 => exact False.elim (h1 hx)
          | z2 => exact List.Mem.tail _ (List.Mem.head _)
      exact nodup_length_le hnod hsub
  · have hsub : ∀ x, x ∈ A → x ∈ [v1 F3.z1, v1 F3.z2] := by
      intro x hx
      cases x with
      | cons a u0 =>
        cases u0
        cases a with
        | z0 => exact False.elim (h0 hx)
        | z1 => exact List.Mem.head _
        | z2 => exact List.Mem.tail _ (List.Mem.head _)
    exact nodup_length_le hnod hsub

def cap2_opt : List (Vec F3 2) :=
  [v2 F3.z0 F3.z0, v2 F3.z0 F3.z1, v2 F3.z1 F3.z0, v2 F3.z1 F3.z1]

theorem cap2_opt_isCapSet : IsCapSet cap2_opt ∧ cap2_opt.length = 4 :=
  ⟨(isCapSetBool_iff cap2_opt).mp (by decide), rfl⟩

theorem vadd_vneg_cancel {n : Nat} (a : Vec F3 n) : vadd a (vneg a) = vzero n := by
  induction a with
  | nil => rfl
  | cons c u ih => simp [vadd, vneg, vzero, F3.add_neg, ih]

theorem vadd_translate_inj {n : Nat} (t u v : Vec F3 n)
    (h : vadd u t = vadd v t) : u = v := by
  induction u with
  | nil => cases v; rfl
  | cons a us ih =>
    cases v with
    | cons b vs =>
      cases t with
      | cons c ts =>
        rcases vec_cons_inj h with ⟨hab, hrest⟩
        have hc : a = b := by
          cases a <;> cases b <;> cases c <;> first | rfl | cases hab
        rw [hc, ih ts vs hrest]

theorem vadd_translate_three {n : Nat} (t x y z : Vec F3 n) :
    vadd (vadd (vadd x t) (vadd y t)) (vadd z t) = vadd (vadd x y) z := by
  induction x with
  | nil => cases y; cases z; cases t; rfl
  | cons a xs ih =>
    cases y with
    | cons b ys =>
      cases z with
      | cons c zs =>
        cases t with
        | cons d ts =>
          simp only [vadd]
          have h1 : ((a + d) + (b + d)) + (c + d) = (a + b) + c := by
            cases a <;> cases b <;> cases c <;> cases d <;> rfl
          rw [h1, ih ts ys zs]

/-- Helper: in `F_3^2`, if `(0,0) ∈ B` and `B` is a Cap Set, then from any antipodal pair `{p, -p}`
    (`p ≠ 0`), `B` contains at most one element (`∃ rep, ∀ x ∈ B, (x = p ∨ x = -p) → x = rep`). -/
theorem antipodal_at_most_one {B : List (Vec F3 2)} (hB : IsCapSet B) (h0 : vzero 2 ∈ B)
    (p : Vec F3 2) (hp0 : vzero 2 ≠ p) :
    ∃ r : Vec F3 2, (r = p ∨ r = vneg p) ∧
      (p ∈ B → r = p) ∧ (vneg p ∈ B → r = vneg p) := by
  by_cases hp : p ∈ B
  · refine ⟨p, Or.inl rfl, fun _ => rfl, ?_⟩
    intro hnp
    exfalso
    have hsum : vadd (vadd (vzero 2) p) (vneg p) = vzero 2 := by
      rcases p with ⟨⟩ | ⟨a, ⟨⟩ | ⟨b, ⟨⟩⟩⟩
      simp [vzero, vneg, vadd, F3.zero_add, F3.add_neg]
    exact hp0 (hB.2 (vzero 2) h0 p hp (vneg p) hnp hsum).1
  · exact ⟨vneg p, Or.inr rfl, fun h => False.elim (hp h), fun _ => rfl⟩

/-- **Sharp `n = 2` Extremal Upper Bound**: Every Cap Set in `F_3^2` has size `≤ 4`! -/
theorem capset_dim2_max (A : List (Vec F3 2)) (hA : IsCapSet A) : A.length ≤ 4 := by
  cases hA_eq : A with
  | nil => simp
  | cons a0 rest =>
    rw [← hA_eq]
    let t := vneg a0
    let B := A.map (fun v => vadd v t)
    have hB_len : B.length = A.length := List.length_map _
    have hB_cap : IsCapSet B := by
      refine ⟨isNodup_map (fun u v h => vadd_translate_inj t u v h) hA.1, ?_⟩
      intro x hx y hy z hz hsum
      rcases List.mem_map.mp hx with ⟨ux, hux, rfl⟩
      rcases List.mem_map.mp hy with ⟨uy, huy, rfl⟩
      rcases List.mem_map.mp hz with ⟨uz, huz, rfl⟩
      rw [vadd_translate_three] at hsum
      rcases hA.2 ux hux uy huy uz huz hsum with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    have h0B : vzero 2 ∈ B := by
      rw [← vadd_vneg_cancel a0]
      apply List.mem_map_of_mem
      rw [hA_eq]; exact List.Mem.head rest
    let p1 := v2 F3.z0 F3.z1
    let p2 := v2 F3.z1 F3.z0
    let p3 := v2 F3.z1 F3.z1
    let p4 := v2 F3.z1 F3.z2
    obtain ⟨r1, hr1_or, hr1_p, hr1_n⟩ := antipodal_at_most_one hB_cap h0B p1 (by decide)
    obtain ⟨r2, hr2_or, hr2_p, hr2_n⟩ := antipodal_at_most_one hB_cap h0B p2 (by decide)
    obtain ⟨r3, hr3_or, hr3_p, hr3_n⟩ := antipodal_at_most_one hB_cap h0B p3 (by decide)
    obtain ⟨r4, hr4_or, hr4_p, hr4_n⟩ := antipodal_at_most_one hB_cap h0B p4 (by decide)
    -- Every `x ∈ B` belongs to `[vzero 2, r1, r2, r3, r4]`:
    have hcover5 : ∀ x, x ∈ B → x = vzero 2 ∨ x = r1 ∨ x = r2 ∨ x = r3 ∨ x = r4 := by
      intro x hx
      rcases x with ⟨⟩ | ⟨c0, ⟨⟩ | ⟨c1, ⟨⟩⟩⟩
      cases c0 <;> cases c1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hr1_p hx).symm)
      · exact Or.inr (Or.inl (hr1_n hx).symm)
      · exact Or.inr (Or.inr (Or.inl (hr2_p hx).symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hr3_p hx).symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hr4_p hx).symm)))
      · exact Or.inr (Or.inr (Or.inl (hr2_n hx).symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hr4_n hx).symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hr3_n hx).symm)))
    -- Cannot have ALL FOUR `r1, r2, r3, r4 ∈ B` (16 sign combinations, each has a zero-sum triple!):
    have hnot_all4 : ¬(r1 ∈ B ∧ r2 ∈ B ∧ r3 ∈ B ∧ r4 ∈ B) := by
      rintro ⟨hb1, hb2, hb3, hb4⟩
      -- Check each of the 2^4 = 16 sign cases:
      have kill {u v w : Vec F3 2} (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B)
          (hne : u ≠ v) (hsum : vadd (vadd u v) w = vzero 2) : False :=
        hne (hB_cap.2 u hu v hv w hw hsum).1
      rcases hr1_or with rfl | rfl <;>
        rcases hr2_or with rfl | rfl <;>
        rcases hr3_or with rfl | rfl <;>
        rcases hr4_or with rfl | rfl
      · exact kill hb2 hb3 hb4 (by decide) rfl
      · exact kill hb1 hb3 hb4 (by decide) rfl
      · exact kill hb1 hb2 hb3 (by decide) rfl
      · exact kill hb1 hb2 hb3 (by decide) rfl
      · exact kill hb1 hb2 hb4 (by decide) rfl
      · exact kill hb1 hb3 hb4 (by decide) rfl
      · exact kill hb1 hb2 hb4 (by decide) rfl
      · exact kill hb2 hb3 hb4 (by decide) rfl
      · exact kill hb2 hb3 hb4 (by decide) rfl
      · exact kill hb1 hb2 hb4 (by decide) rfl
      · exact kill hb1 hb3 hb4 (by decide) rfl
      · exact kill hb1 hb2 hb4 (by decide) rfl
      · exact kill hb1 hb2 hb3 (by decide) rfl
      · exact kill hb1 hb2 hb3 (by decide) rfl
      · exact kill hb1 hb3 hb4 (by decide) rfl
      · exact kill hb2 hb3 hb4 (by decide) rfl
    -- Hence at least one of `r1, r2, r3, r4` is NOT in `B`, so `B` fits in a 4-element list!
    rw [← hB_len]
    by_cases h1 : r1 ∈ B
    · by_cases h2 : r2 ∈ B
      · by_cases h3 : r3 ∈ B
        · have h4 : r4 ∉ B := fun h4 => hnot_all4 ⟨h1, h2, h3, h4⟩
          apply nodup_length_le hB_cap.1 (ys := [vzero 2, r1, r2, r3])
          intro x hx
          rcases hcover5 x hx with rfl | rfl | rfl | rfl | rfl
          · exact List.Mem.head _
          · exact List.Mem.tail _ (List.Mem.head _)
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          · exact False.elim (h4 hx)
        · apply nodup_length_le hB_cap.1 (ys := [vzero 2, r1, r2, r4])
          intro x hx
          rcases hcover5 x hx with rfl | rfl | rfl | rfl | rfl
          · exact List.Mem.head _
          · exact List.Mem.tail _ (List.Mem.head _)
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          · exact False.elim (h3 hx)
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      · apply nodup_length_le hB_cap.1 (ys := [vzero 2, r1, r3, r4])
        intro x hx
        rcases hcover5 x hx with rfl | rfl | rfl | rfl | rfl
        · exact List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.head _)
        · exact False.elim (h2 hx)
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    · apply nodup_length_le hB_cap.1 (ys := [vzero 2, r2, r3, r4])
      intro x hx
      rcases hcover5 x hx with rfl | rfl | rfl | rfl | rfl
      · exact List.Mem.head _
      · exact False.elim (h1 hx)
      · exact List.Mem.tail _ (List.Mem.head _)
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-- Explicit algebraic 9-Cap in `F_3^3`: paraboloid `{(x, y, 2(x^2 + y^2)) : x, y ∈ F_3}`. -/
def cap3_opt : List (Vec F3 3) :=
  (allVecs 2).map (fun u =>
    match u with
    | Vec.cons x (Vec.cons y Vec.nil) =>
      v3 x y (F3.z2 * (x * x + y * y)))

theorem cap3_opt_isCapSet : IsCapSet cap3_opt ∧ cap3_opt.length = 9 :=
  ⟨(isCapSetBool_iff cap3_opt).mp (by decide), by decide⟩

/-- Explicit algebraic **20-Cap in `F_3^4` (Pellegrino 1971)**:
    Non-zero points of the elliptic quadric cone `v₀² + v₁² + v₂ v₃ = 0`. -/
def quadric4Zero : Vec F3 4 → Bool
  | Vec.cons a (Vec.cons b (Vec.cons c (Vec.cons d Vec.nil))) =>
    decide (a * a + b * b + c * d = F3.z0)

def cap4_20 : List (Vec F3 4) :=
  (allVecs 4).filter (fun v => decide (v ≠ vzero 4) && quadric4Zero v)

theorem cap4_20_isCapSet : IsCapSet cap4_20 ∧ cap4_20.length = 20 :=
  ⟨(isCapSetBool_iff cap4_20).mp (by decide), by decide⟩

/-! ### Sharp `n = 3` Upper Bound (`|A| ≤ 9`) via 39-Plane Incidence Double Counting -/

/-- The 13 projective normal directions in `PG(2, 3)`. -/
def normals3 : List (Vec F3 3) :=
  [v3 F3.z1 F3.z0 F3.z0,
   v3 F3.z0 F3.z1 F3.z0,
   v3 F3.z0 F3.z0 F3.z1,
   v3 F3.z1 F3.z1 F3.z0,
   v3 F3.z1 F3.z2 F3.z0,
   v3 F3.z1 F3.z0 F3.z1,
   v3 F3.z1 F3.z0 F3.z2,
   v3 F3.z0 F3.z1 F3.z1,
   v3 F3.z0 F3.z1 F3.z2,
   v3 F3.z1 F3.z1 F3.z1,
   v3 F3.z1 F3.z1 F3.z2,
   v3 F3.z1 F3.z2 F3.z1,
   v3 F3.z1 F3.z2 F3.z2]

/-- Coordinate projection of an affine plane `dot n v = rhs` onto `F_3^2` (`n ≠ 0`),
    defined by direct constructor matching on the first two coordinates of `n`. -/
def projPlane : Vec F3 3 → Vec F3 3 → Vec F3 2
  | Vec.cons F3.z0 (Vec.cons F3.z0 _), Vec.cons x (Vec.cons y _) => v2 x y
  | Vec.cons F3.z0 _, Vec.cons x (Vec.cons _ (Vec.cons z Vec.nil)) => v2 x z
  | _, Vec.cons _ (Vec.cons y (Vec.cons z Vec.nil)) => v2 y z

theorem projPlane_vadd (n u v : Vec F3 3) :
    projPlane n (vadd u v) = vadd (projPlane n u) (projPlane n v) := by
  match n, u, v with
  | Vec.cons a (Vec.cons b (Vec.cons _ Vec.nil)),
    Vec.cons u0 (Vec.cons u1 (Vec.cons u2 Vec.nil)),
    Vec.cons w0 (Vec.cons w1 (Vec.cons w2 Vec.nil)) =>
    cases a <;> cases b <;> rfl

theorem projPlane_zero (n : Vec F3 3) : projPlane n (vzero 3) = vzero 2 := by
  match n with
  | Vec.cons a (Vec.cons b (Vec.cons _ Vec.nil)) =>
    cases a <;> cases b <;> rfl

theorem normals3_nonzero (n : Vec F3 3) (hn : n ∈ normals3) : n ≠ vzero 3 := by
  have hall : normals3.all (fun m => decide (m ≠ vzero 3)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall n hn)

theorem projPlane_inj_on_plane {n : Vec F3 3} (hn : n ≠ vzero 3) {rhs : F3}
    {u v : Vec F3 3} (hu : dot n u = rhs) (hv : dot n v = rhs)
    (hproj : projPlane n u = projPlane n v) : u = v := by
  match n, u, v with
  | Vec.cons a (Vec.cons b (Vec.cons c Vec.nil)),
    Vec.cons u0 (Vec.cons u1 (Vec.cons u2 Vec.nil)),
    Vec.cons w0 (Vec.cons w1 (Vec.cons w2 Vec.nil)) =>
    simp only [dot, F3.add_zero] at hu hv
    have cancel_add {k x1 x2 r : F3} (hk : k ≠ F3.z0) (h1 : k * x1 + r = k * x2 + r) : x1 = x2 := by
      cases k <;> cases x1 <;> cases x2 <;> cases r <;> first | exact False.elim (hk rfl) | rfl | cases h1
    have cancel_mul {k x1 x2 : F3} (hk : k ≠ F3.z0) (h1 : k * x1 = k * x2) : x1 = x2 := by
      cases k <;> cases x1 <;> cases x2 <;> first | exact False.elim (hk rfl) | rfl | cases h1
    cases a with
    | z0 =>
      cases b with
      | z0 =>
        have hc : c ≠ F3.z0 := fun hc0 => by subst hc0; exact hn rfl
        simp only [projPlane, v2] at hproj
        rcases vec_cons_inj hproj with ⟨hx, hyt⟩
        rcases vec_cons_inj hyt with ⟨hy, _⟩
        subst hx; subst hy
        simp only [F3.zero_mul, F3.zero_add] at hu hv
        have hz : u2 = w2 := cancel_mul hc (hu.trans hv.symm)
        subst hz; rfl
      | z1 =>
        simp only [projPlane, v2] at hproj
        rcases vec_cons_inj hproj with ⟨hx, hzt⟩
        rcases vec_cons_inj hzt with ⟨hz, _⟩
        subst hx; subst hz
        simp only [F3.zero_mul, F3.zero_add] at hu hv
        have hy : u1 = w1 := cancel_add (by decide : F3.z1 ≠ F3.z0) (hu.trans hv.symm)
        subst hy; rfl
      | z2 =>
        simp only [projPlane, v2] at hproj
        rcases vec_cons_inj hproj with ⟨hx, hzt⟩
        rcases vec_cons_inj hzt with ⟨hz, _⟩
        subst hx; subst hz
        simp only [F3.zero_mul, F3.zero_add] at hu hv
        have hy : u1 = w1 := cancel_add (by decide : F3.z2 ≠ F3.z0) (hu.trans hv.symm)
        subst hy; rfl
    | z1 =>
      simp only [projPlane, v2] at hproj
      rcases vec_cons_inj hproj with ⟨hy, hzt⟩
      rcases vec_cons_inj hzt with ⟨hz, _⟩
      subst hy; subst hz
      have hx : u0 = w0 := cancel_add (by decide : F3.z1 ≠ F3.z0) (hu.trans hv.symm)
      subst hx; rfl
    | z2 =>
      simp only [projPlane, v2] at hproj
      rcases vec_cons_inj hproj with ⟨hy, hzt⟩
      rcases vec_cons_inj hzt with ⟨hz, _⟩
      subst hy; subst hz
      have hx : u0 = w0 := cancel_add (by decide : F3.z2 ≠ F3.z0) (hu.trans hv.symm)
      subst hx; rfl

theorem map_plane_nod {n : Vec F3 3} (hn0 : n ≠ vzero 3) {rhs : F3} :
    ∀ {xs : List (Vec F3 3)}, IsNodup xs →
      (∀ v, v ∈ xs → dot n v = rhs) → IsNodup (xs.map (projPlane n))
  | [], _, _ => IsNodup.nil
  | v :: vs, IsNodup.cons hnot hnod, hplane => by
    simp only [List.map_cons]
    apply IsNodup.cons
    · intro hm
      rcases List.mem_map.mp hm with ⟨w, hw, heq⟩
      have hvw : w = v :=
        projPlane_inj_on_plane hn0 (hplane w (List.Mem.tail v hw))
          (hplane v (List.Mem.head vs)) heq
      exact hnot (hvw ▸ hw)
    · exact map_plane_nod hn0 hnod (fun w hw => hplane w (List.Mem.tail v hw))

theorem plane_capset_le_four (A : List (Vec F3 3)) (hA : IsCapSet A)
    (n : Vec F3 3) (hn : n ∈ normals3) (rhs : F3) :
    (A.filter (fun v => decide (dot n v = rhs))).length ≤ 4 := by
  let P := A.filter (fun v => decide (dot n v = rhs))
  have hP_nod : IsNodup P := isNodup_filter _ hA.1
  let P2 := P.map (projPlane n)
  have hlen : P2.length = P.length := List.length_map _
  have hn0 : n ≠ vzero 3 := normals3_nonzero n hn
  have hP2_nod : IsNodup P2 :=
    map_plane_nod hn0 hP_nod (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2)
  have hP2_cap : IsCapSet P2 := by
    refine ⟨hP2_nod, ?_⟩
    intro x hx y hy z hz hsum2
    rcases List.mem_map.mp hx with ⟨ux, hux, rfl⟩
    rcases List.mem_map.mp hy with ⟨uy, huy, rfl⟩
    rcases List.mem_map.mp hz with ⟨uz, huz, rfl⟩
    -- Notice: on `dot n u = rhs`, DOES `projPlane n ux + projPlane n uy + projPlane n uz = 0`
    -- imply `ux + uy + uz = 0`?!
    -- YES!! Because `dot n (ux + uy + uz) = rhs + rhs + rhs = 0 = dot n (vzero 3)`, AND
    -- `projPlane n (ux + uy + uz) = 0 = projPlane n (vzero 3)`, so by `projPlane_inj_on_plane`
    -- on the `rhs = z0` plane, `ux + uy + uz = vzero 3`!!
    have hux_d : dot n ux = rhs := of_decide_eq_true (List.mem_filter.mp hux).2
    have huy_d : dot n uy = rhs := of_decide_eq_true (List.mem_filter.mp huy).2
    have huz_d : dot n uz = rhs := of_decide_eq_true (List.mem_filter.mp huz).2
    have hdot_sum : dot n (vadd (vadd ux uy) uz) = F3.z0 := by
      -- dot is linear in the right argument too!
      have dot_right (m p q : Vec F3 3) : dot m (vadd p q) = dot m p + dot m q := by
        rcases m with ⟨⟩ | ⟨m0, ⟨⟩ | ⟨m1, ⟨⟩ | ⟨m2, ⟨⟩⟩⟩⟩
        rcases p with ⟨⟩ | ⟨p0, ⟨⟩ | ⟨p1, ⟨⟩ | ⟨p2, ⟨⟩⟩⟩⟩
        rcases q with ⟨⟩ | ⟨q0, ⟨⟩ | ⟨q1, ⟨⟩ | ⟨q2, ⟨⟩⟩⟩⟩
        simp only [vadd, dot, F3.left_distrib, F3.add_zero]
        have s3 (a1 a2 a3 b1 b2 b3 : F3) :
            (a1 + b1) + ((a2 + b2) + (a3 + b3)) = (a1 + (a2 + a3)) + (b1 + (b2 + b3)) := by
          cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl
        exact s3 (m0 * p0) (m1 * p1) (m2 * p2) (m0 * q0) (m1 * q1) (m2 * q2)
      rw [dot_right, dot_right, hux_d, huy_d, huz_d, F3.char_three]
    have hdot_z : dot n (vzero 3) = F3.z0 := by
      rcases n with ⟨⟩ | ⟨a, ⟨⟩ | ⟨b, ⟨⟩ | ⟨c, ⟨⟩⟩⟩⟩
      simp [vzero, dot, F3.mul_zero, F3.add_zero]
    have hproj_sum : projPlane n (vadd (vadd ux uy) uz) = projPlane n (vzero 3) := by
      rw [projPlane_vadd, projPlane_vadd, projPlane_zero, hsum2]
    have hsum3 : vadd (vadd ux uy) uz = vzero 3 :=
      projPlane_inj_on_plane hn0 hdot_sum hdot_z hproj_sum
    rcases hA.2 ux (List.mem_filter.mp hux).1
                uy (List.mem_filter.mp huy).1
                uz (List.mem_filter.mp huz).1 hsum3 with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  rw [← hlen]
  exact capset_dim2_max P2 hP2_cap

/-! ### `n = 6`: Hill / Calderbank–Fishburn 112-Cap via Order-14 Galois Symmetry -/

/-- Strict constructor wrapper forcing call-by-value evaluation of each `F3` coordinate
    during kernel call-by-name WHNF reduction (prevents `5^k` thunk duplication in `iterT6 k`!). -/
def strictCons {n : Nat} (a : F3) (u : Vec F3 n) : Vec F3 (n + 1) :=
  match a with
  | F3.z0 => Vec.cons F3.z0 u
  | F3.z1 => Vec.cons F3.z1 u
  | F3.z2 => Vec.cons F3.z2 u

theorem strictCons_eq {n : Nat} (a : F3) (u : Vec F3 n) : strictCons a u = Vec.cons a u := by
  cases a <;> rfl

def strictV6 (a b c d e f : F3) : Vec F3 6 :=
  strictCons a (strictCons b (strictCons c (strictCons d (strictCons e (strictCons f Vec.nil)))))

theorem strictV6_eq (a b c d e f : F3) : strictV6 a b c d e f = v6 a b c d e f := by
  simp only [strictV6, v6, strictCons_eq]

/-- Explicit F_3-linear operator `T6` on `F_3^6` corresponding to multiplication by `g^52`
    in `F_{3^6} = F_3[x]/(x^6 + x + 2)`, of exact multiplicative order `14`. -/
def T6 : Vec F3 6 → Vec F3 6
  | Vec.cons v0 (Vec.cons v1 (Vec.cons v2 (Vec.cons v3 (Vec.cons v4 (Vec.cons v5 Vec.nil))))) =>
    strictV6 (v0 + v1 + v2 + v4 + F3.z2 * v5)
             (F3.z2 * v0 + v3 + F3.z2 * v4 + F3.z2 * v5)
             (v0 + F3.z2 * v1 + v4 + F3.z2 * v5)
             (v1 + F3.z2 * v2 + v5)
             (v0 + v2 + F3.z2 * v3)
             (v0 + v1 + v3 + F3.z2 * v4)

def iterT6 : Nat → Vec F3 6 → Vec F3 6
  | 0, v => v
  | k + 1, v => T6 (iterT6 k v)

theorem T6_vadd (u v : Vec F3 6) : T6 (vadd u v) = vadd (T6 u) (T6 v) := by
  match u, v with
  | Vec.cons u0 (Vec.cons u1 (Vec.cons u2 (Vec.cons u3 (Vec.cons u4 (Vec.cons u5 Vec.nil))))),
    Vec.cons w0 (Vec.cons w1 (Vec.cons w2 (Vec.cons w3 (Vec.cons w4 (Vec.cons w5 Vec.nil))))) =>
    simp only [vadd, T6, strictV6_eq, v6]
    have add_swap (p q r s : F3) : (p + q) + (r + s) = (p + r) + (q + s) := by
      cases p <;> cases q <;> cases r <;> cases s <;> rfl
    have z2_dist (p q : F3) : F3.z2 * (p + q) = F3.z2 * p + F3.z2 * q := F3.left_distrib F3.z2 p q
    have c0 : (u0 + w0) + (u1 + w1) + (u2 + w2) + (u4 + w4) + F3.z2 * (u5 + w5) =
        (u0 + u1 + u2 + u4 + F3.z2 * u5) + (w0 + w1 + w2 + w4 + F3.z2 * w5) := by
      rw [z2_dist u5 w5,
          add_swap u0 w0 u1 w1,
          add_swap (u0 + u1) (w0 + w1) u2 w2,
          add_swap (u0 + u1 + u2) (w0 + w1 + w2) u4 w4,
          add_swap (u0 + u1 + u2 + u4) (w0 + w1 + w2 + w4) (F3.z2 * u5) (F3.z2 * w5)]
    have c1 : F3.z2 * (u0 + w0) + (u3 + w3) + F3.z2 * (u4 + w4) + F3.z2 * (u5 + w5) =
        (F3.z2 * u0 + u3 + F3.z2 * u4 + F3.z2 * u5) + (F3.z2 * w0 + w3 + F3.z2 * w4 + F3.z2 * w5) := by
      rw [z2_dist u0 w0, z2_dist u4 w4, z2_dist u5 w5,
          add_swap (F3.z2 * u0) (F3.z2 * w0) u3 w3,
          add_swap (F3.z2 * u0 + u3) (F3.z2 * w0 + w3) (F3.z2 * u4) (F3.z2 * w4),
          add_swap (F3.z2 * u0 + u3 + F3.z2 * u4) (F3.z2 * w0 + w3 + F3.z2 * w4) (F3.z2 * u5) (F3.z2 * w5)]
    have c2 : (u0 + w0) + F3.z2 * (u1 + w1) + (u4 + w4) + F3.z2 * (u5 + w5) =
        (u0 + F3.z2 * u1 + u4 + F3.z2 * u5) + (w0 + F3.z2 * w1 + w4 + F3.z2 * w5) := by
      rw [z2_dist u1 w1, z2_dist u5 w5,
          add_swap u0 w0 (F3.z2 * u1) (F3.z2 * w1),
          add_swap (u0 + F3.z2 * u1) (w0 + F3.z2 * w1) u4 w4,
          add_swap (u0 + F3.z2 * u1 + u4) (w0 + F3.z2 * w1 + w4) (F3.z2 * u5) (F3.z2 * w5)]
    have c3 : (u1 + w1) + F3.z2 * (u2 + w2) + (u5 + w5) =
        (u1 + F3.z2 * u2 + u5) + (w1 + F3.z2 * w2 + w5) := by
      rw [z2_dist u2 w2,
          add_swap u1 w1 (F3.z2 * u2) (F3.z2 * w2),
          add_swap (u1 + F3.z2 * u2) (w1 + F3.z2 * w2) u5 w5]
    have c4 : (u0 + w0) + (u2 + w2) + F3.z2 * (u3 + w3) =
        (u0 + u2 + F3.z2 * u3) + (w0 + w2 + F3.z2 * w3) := by
      rw [z2_dist u3 w3,
          add_swap u0 w0 u2 w2,
          add_swap (u0 + u2) (w0 + w2) (F3.z2 * u3) (F3.z2 * w3)]
    have c5 : (u0 + w0) + (u1 + w1) + (u3 + w3) + F3.z2 * (u4 + w4) =
        (u0 + u1 + u3 + F3.z2 * u4) + (w0 + w1 + w3 + F3.z2 * w4) := by
      rw [z2_dist u4 w4,
          add_swap u0 w0 u1 w1,
          add_swap (u0 + u1) (w0 + w1) u3 w3,
          add_swap (u0 + u1 + u3) (w0 + w1 + w3) (F3.z2 * u4) (F3.z2 * w4)]
    rw [c0, c1, c2, c3, c4, c5]

theorem vsmul_z0_eq {n : Nat} (u : Vec F3 n) : vsmul F3.z0 u = vzero n := by
  induction u with | nil => rfl | cons a _ ih => simp [vsmul, vzero, F3.zero_mul, ih]

theorem vsmul_z1_eq {n : Nat} (u : Vec F3 n) : vsmul F3.z1 u = u := by
  induction u with | nil => rfl | cons a _ ih => simp [vsmul, F3.one_mul, ih]

theorem vsmul_z2_eq {n : Nat} (u : Vec F3 n) : vsmul F3.z2 u = vadd u u := by
  induction u with
  | nil => rfl
  | cons a _ ih =>
    have dbl : F3.z2 * a = a + a := by cases a <;> rfl
    simp [vsmul, vadd, dbl, ih]

theorem T6_vsmul (c : F3) (u : Vec F3 6) : T6 (vsmul c u) = vsmul c (T6 u) := by
  cases c with
  | z0 => rw [vsmul_z0_eq, vsmul_z0_eq]; rfl
  | z1 => rw [vsmul_z1_eq, vsmul_z1_eq]
  | z2 => rw [vsmul_z2_eq, vsmul_z2_eq, T6_vadd]

theorem iterT6_vadd (k : Nat) (u v : Vec F3 6) :
    iterT6 k (vadd u v) = vadd (iterT6 k u) (iterT6 k v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterT6, ih, T6_vadd]

theorem iterT6_vsmul (k : Nat) (c : F3) (u : Vec F3 6) :
    iterT6 k (vsmul c u) = vsmul c (iterT6 k u) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterT6, ih, T6_vsmul]

theorem iterT6_vzero (k : Nat) : iterT6 k (vzero 6) = vzero 6 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterT6, ih]; rfl

theorem iterT6_add (a b : Nat) (v : Vec F3 6) :
    iterT6 (a + b) v = iterT6 a (iterT6 b v) := by
  induction a with
  | zero => simp [iterT6]
  | succ a ih => simp only [Nat.succ_add, iterT6, ih]

def e6_0 : Vec F3 6 := v6 F3.z1 F3.z0 F3.z0 F3.z0 F3.z0 F3.z0
def e6_1 : Vec F3 6 := v6 F3.z0 F3.z1 F3.z0 F3.z0 F3.z0 F3.z0
def e6_2 : Vec F3 6 := v6 F3.z0 F3.z0 F3.z1 F3.z0 F3.z0 F3.z0
def e6_3 : Vec F3 6 := v6 F3.z0 F3.z0 F3.z0 F3.z1 F3.z0 F3.z0
def e6_4 : Vec F3 6 := v6 F3.z0 F3.z0 F3.z0 F3.z0 F3.z1 F3.z0
def e6_5 : Vec F3 6 := v6 F3.z0 F3.z0 F3.z0 F3.z0 F3.z0 F3.z1

theorem iterT6_14_e0 : iterT6 14 e6_0 = e6_0 := by decide
theorem iterT6_14_e1 : iterT6 14 e6_1 = e6_1 := by decide
theorem iterT6_14_e2 : iterT6 14 e6_2 = e6_2 := by decide
theorem iterT6_14_e3 : iterT6 14 e6_3 = e6_3 := by decide
theorem iterT6_14_e4 : iterT6 14 e6_4 = e6_4 := by decide
theorem iterT6_14_e5 : iterT6 14 e6_5 = e6_5 := by decide

/-- Standard basis decomposition of `Vec F3 6` proves `iterT6 14 v = v` in 6 evaluations! -/
theorem iterT6_14_id (v : Vec F3 6) : iterT6 14 v = v := by
  match v with
  | Vec.cons a0 (Vec.cons a1 (Vec.cons a2 (Vec.cons a3 (Vec.cons a4 (Vec.cons a5 Vec.nil))))) =>
    have hdec :
        Vec.cons a0 (Vec.cons a1 (Vec.cons a2 (Vec.cons a3 (Vec.cons a4 (Vec.cons a5 Vec.nil))))) =
        vadd (vsmul a0 e6_0) (vadd (vsmul a1 e6_1) (vadd (vsmul a2 e6_2)
          (vadd (vsmul a3 e6_3) (vadd (vsmul a4 e6_4) (vsmul a5 e6_5))))) := by
      simp only [e6_0, e6_1, e6_2, e6_3, e6_4, e6_5, v6, vsmul, vadd, F3.mul_zero, F3.mul_one,
        F3.add_zero, F3.zero_add]
    conv => lhs; rw [hdec]
    rw [iterT6_vadd, iterT6_vadd, iterT6_vadd, iterT6_vadd, iterT6_vadd,
        iterT6_vsmul, iterT6_vsmul, iterT6_vsmul, iterT6_vsmul, iterT6_vsmul, iterT6_vsmul,
        iterT6_14_e0, iterT6_14_e1, iterT6_14_e2, iterT6_14_e3, iterT6_14_e4, iterT6_14_e5,
        ← hdec]

theorem iterT6_inj (k : Nat) {u v : Vec F3 6} (h : iterT6 k u = iterT6 k v) : u = v := by
  let m := (14 - k % 14) % 14
  --Simpler: apply `iterT6 (14 * k)`? Wait: `m + k = 14 * q`!
  -- Even simpler: by induction on `k`, it suffices that `T6` is injective!
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [iterT6] at h
    have h1 : iterT6 13 (T6 (iterT6 k u)) = iterT6 13 (T6 (iterT6 k v)) := congrArg (iterT6 13) h
    have h14 (w : Vec F3 6) : iterT6 13 (T6 w) = iterT6 14 w := by
      have ha : iterT6 (13 + 1) w = iterT6 13 (iterT6 1 w) := iterT6_add 13 1 w
      exact ha.symm
    rw [h14, h14, iterT6_14_id, iterT6_14_id] at h1
    exact ih h1

/-- The 8 cyclotomic seed vectors generating Hill / Calderbank–Fishburn's **112-Cap in `F_3^6`**. -/
def seeds112 : List (Vec F3 6) :=
  [v6 F3.z1 F3.z0 F3.z0 F3.z0 F3.z0 F3.z0,
   v6 F3.z0 F3.z1 F3.z0 F3.z0 F3.z0 F3.z0,
   v6 F3.z2 F3.z1 F3.z0 F3.z0 F3.z0 F3.z1,
   v6 F3.z0 F3.z0 F3.z1 F3.z1 F3.z1 F3.z0,
   v6 F3.z1 F3.z2 F3.z0 F3.z2 F3.z1 F3.z0,
   v6 F3.z2 F3.z2 F3.z1 F3.z1 F3.z2 F3.z2,
   v6 F3.z1 F3.z2 F3.z0 F3.z2 F3.z2 F3.z0,
   v6 F3.z2 F3.z1 F3.z2 F3.z0 F3.z1 F3.z1]

/-- Fast pure-Bool equality and membership on `Vec F3 n` (avoids `DecidableEq` proof-term bloat
    during kernel reduction!). -/
def beqF3 : F3 → F3 → Bool
  | F3.z0, F3.z0 => true
  | F3.z1, F3.z1 => true
  | F3.z2, F3.z2 => true
  | _, _ => false

theorem beqF3_iff (a b : F3) : beqF3 a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

def beqVec : {n : Nat} → Vec F3 n → Vec F3 n → Bool
  | 0, Vec.nil, Vec.nil => true
  | _ + 1, Vec.cons a u, Vec.cons b v => beqF3 a b && beqVec u v

theorem beqVec_iff : ∀ {n : Nat} (u v : Vec F3 n), beqVec u v = true ↔ u = v
  | 0, Vec.nil, Vec.nil => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ + 1, Vec.cons a u, Vec.cons b v => by
    simp only [beqVec, Bool.and_eq_true, beqF3_iff, beqVec_iff u v]
    exact ⟨fun ⟨ha, hu⟩ => ha ▸ hu ▸ rfl, fun h => vec_cons_inj h⟩

/-- Inductive 6-level ternary trie (`VecTrie n`) over `Vec F3 n` (no type-level recursion!),
    making duplicate-detection and membership queries on `cap6_112` run in O(1) (`6` steps)! -/
inductive VecTrie : Nat → Type where
  | leaf : Bool → VecTrie 0
  | node {n : Nat} : VecTrie n → VecTrie n → VecTrie n → VecTrie (n + 1)

def trieEmpty : (n : Nat) → VecTrie n
  | 0 => VecTrie.leaf false
  | n + 1 => VecTrie.node (trieEmpty n) (trieEmpty n) (trieEmpty n)

def trieGet : {n : Nat} → VecTrie n → Vec F3 n → Bool
  | 0, VecTrie.leaf b, Vec.nil => b
  | _ + 1, VecTrie.node t0 _ _, Vec.cons F3.z0 u => trieGet t0 u
  | _ + 1, VecTrie.node _ t1 _, Vec.cons F3.z1 u => trieGet t1 u
  | _ + 1, VecTrie.node _ _ t2, Vec.cons F3.z2 u => trieGet t2 u

def trieInsert : {n : Nat} → VecTrie n → Vec F3 n → VecTrie n
  | 0, VecTrie.leaf _, Vec.nil => VecTrie.leaf true
  | _ + 1, VecTrie.node t0 t1 t2, Vec.cons F3.z0 u => VecTrie.node (trieInsert t0 u) t1 t2
  | _ + 1, VecTrie.node t0 t1 t2, Vec.cons F3.z1 u => VecTrie.node t0 (trieInsert t1 u) t2
  | _ + 1, VecTrie.node t0 t1 t2, Vec.cons F3.z2 u => VecTrie.node t0 t1 (trieInsert t2 u)

theorem trieGet_empty : ∀ {n : Nat} (v : Vec F3 n), trieGet (trieEmpty n) v = false
  | 0, Vec.nil => rfl
  | _ + 1, Vec.cons c u => by cases c <;> exact trieGet_empty u

theorem trieGet_insert : ∀ {n : Nat} (tr : VecTrie n) (x y : Vec F3 n),
    trieGet (trieInsert tr x) y = (beqVec y x || trieGet tr y)
  | 0, VecTrie.leaf _, Vec.nil, Vec.nil => rfl
  | _ + 1, VecTrie.node t0 t1 t2, Vec.cons cx ux, Vec.cons cy uy => by
    cases cx <;> cases cy <;>
      simp only [trieInsert, trieGet, beqVec, beqF3, Bool.true_and, Bool.false_and, Bool.false_or]
    · exact trieGet_insert t0 ux uy
    · exact trieGet_insert t1 ux uy
    · exact trieGet_insert t2 ux uy

def buildTrieNodup {n : Nat} : List (Vec F3 n) → Option (VecTrie n)
  | [] => some (trieEmpty n)
  | x :: xs =>
    match buildTrieNodup xs with
    | none => none
    | some tr => if trieGet tr x then none else some (trieInsert tr x)

theorem buildTrieNodup_some {n : Nat} :
    ∀ {xs : List (Vec F3 n)} {tr : VecTrie n},
      buildTrieNodup xs = some tr →
      IsNodup xs ∧ ∀ y : Vec F3 n, (trieGet tr y = true ↔ y ∈ xs)
  | [], tr, h => by
    injection h with htr; subst htr
    refine ⟨IsNodup.nil, fun y => ⟨fun hy => ?_, fun hy => by cases hy⟩⟩
    rw [trieGet_empty] at hy; cases hy
  | x :: xs, tr, h => by
    simp only [buildTrieNodup] at h
    split at h
    · cases h
    · rename_i sub hsub
      rcases buildTrieNodup_some hsub with ⟨hnod_xs, hmem_xs⟩
      split at h
      · cases h
      · rename_i hget_false
        injection h with htr; subst htr
        have hx_not : x ∉ xs := by
          intro hx_in
          exact hget_false ((hmem_xs x).mpr hx_in)
        refine ⟨IsNodup.cons hx_not hnod_xs, fun y => ?_⟩
        rw [trieGet_insert, Bool.or_eq_true, beqVec_iff, hmem_xs y]
        exact ⟨fun h => h.elim (fun hyx => hyx ▸ List.Mem.head xs) (List.Mem.tail x),
               fun h => by cases h with | head => exact Or.inl rfl | tail _ hm => exact Or.inr hm⟩

def forceF3 {α : Type} (x : F3) (k : F3 → α) : α :=
  match x with
  | F3.z0 => k F3.z0
  | F3.z1 => k F3.z1
  | F3.z2 => k F3.z2

theorem forceF3_eq {α : Type} (x : F3) (k : F3 → α) : forceF3 x k = k x := by
  cases x <;> rfl

/-- Full call-by-value normalizer on `Vec F3 6`: reduces all 6 coordinates to literal constructors
    `z0 | z1 | z2` before passing the normalized vector to continuation `k`, eliminating `2^14`
    call-by-name recomputation in `buildOrbit`! -/
def forceVec6 {α : Type} (v : Vec F3 6) (k : Vec F3 6 → α) : α :=
  match v with
  | Vec.cons a0 (Vec.cons a1 (Vec.cons a2 (Vec.cons a3 (Vec.cons a4 (Vec.cons a5 Vec.nil))))) =>
    forceF3 a0 fun b0 =>
    forceF3 a1 fun b1 =>
    forceF3 a2 fun b2 =>
    forceF3 a3 fun b3 =>
    forceF3 a4 fun b4 =>
    forceF3 a5 fun b5 =>
      k (v6 b0 b1 b2 b3 b4 b5)

theorem forceVec6_eq {α : Type} (v : Vec F3 6) (k : Vec F3 6 → α) : forceVec6 v k = k v := by
  match v with
  | Vec.cons a0 (Vec.cons a1 (Vec.cons a2 (Vec.cons a3 (Vec.cons a4 (Vec.cons a5 Vec.nil))))) =>
    simp only [forceVec6, forceF3_eq, v6]

/-- O(m) strict iterative orbit builder: `buildOrbit m v = [v, T6 v, ..., iterT6 (m-1) v]`. -/
def buildOrbit : Nat → Vec F3 6 → List (Vec F3 6)
  | 0, _ => []
  | m + 1, v => v :: forceVec6 (T6 v) (fun w => buildOrbit m w)

theorem iterT6_shift (k : Nat) (v : Vec F3 6) : iterT6 k (T6 v) = iterT6 (k + 1) v := by
  have h : iterT6 (k + 1) v = iterT6 k (iterT6 1 v) := iterT6_add k 1 v
  exact h.symm

theorem mem_buildOrbit_iff :
    ∀ (m : Nat) (s x : Vec F3 6),
      x ∈ buildOrbit m s ↔ ∃ k, k < m ∧ x = iterT6 k s
  | 0, _, _ => ⟨(fun h => by cases h), (fun ⟨_, hk, _⟩ => by omega)⟩
  | m + 1, s, x => by
    simp only [buildOrbit, forceVec6_eq]
    constructor
    · intro hx
      cases hx with
      | head => exact ⟨0, by omega, rfl⟩
      | tail _ hm =>
        rcases (mem_buildOrbit_iff m (T6 s) x).mp hm with ⟨k, hkm, rfl⟩
        exact ⟨k + 1, by omega, iterT6_shift k s⟩
    · rintro ⟨k, hkm, rfl⟩
      cases k with
      | zero => exact List.Mem.head _
      | succ k =>
        apply List.Mem.tail
        rw [← iterT6_shift k s]
        exact (mem_buildOrbit_iff m (T6 s) _).mpr ⟨k, by omega, rfl⟩

def orbit14 (s : Vec F3 6) : List (Vec F3 6) := buildOrbit 14 s

def cap6_112 : List (Vec F3 6) := seeds112.flatMap orbit14

theorem T6_closed_orbit14 (s v : Vec F3 6) (hv : v ∈ orbit14 s) : T6 v ∈ orbit14 s := by
  rw [orbit14, mem_buildOrbit_iff] at hv ⊢
  rcases hv with ⟨k, hk14, rfl⟩
  by_cases hk13 : k = 13
  · subst hk13
    refine ⟨0, by omega, ?_⟩
    show T6 (iterT6 13 s) = s
    exact iterT6_14_id s
  · exact ⟨k + 1, by omega, rfl⟩

theorem iterT6_closed_cap112 (m : Nat) :
    ∀ v, v ∈ cap6_112 → iterT6 m v ∈ cap6_112 := by
  induction m with
  | zero => intro v hv; exact hv
  | succ m ih =>
    intro v hv
    have hm := ih v hv
    simp only [cap6_112, List.mem_flatMap] at hm ⊢
    rcases hm with ⟨s, hs, horb⟩
    exact ⟨s, hs, T6_closed_orbit14 s (iterT6 m v) horb⟩

/-- O(1)-Trie + Equivariant Orbit Check (`112` insertions + `896` O(1) lookups!): -/
theorem buildOrbit_length : ∀ (m : Nat) (v : Vec F3 6), (buildOrbit m v).length = m
  | 0, _ => rfl
  | m + 1, v => by simp [buildOrbit, forceVec6_eq, buildOrbit_length m (T6 v)]

theorem cap6_112_length : cap6_112.length = 112 := by
  unfold cap6_112
  have h14 : ∀ s, (orbit14 s).length = 14 := fun s => buildOrbit_length 14 s
  simp only [seeds112, List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.length_nil, h14]

/-- Generic O(1)-Trie + Equivariant Orbit Verifier over arbitrary lists `xs` and `seeds`
    (keeps `xs` abstract during soundness proof so elaboration never unfolds `cap6_112`!). -/
def checkTrieEquivariant (seeds xs : List (Vec F3 6)) : Bool :=
  match buildTrieNodup xs with
  | none => false
  | some tr =>
    seeds.all (fun s =>
      xs.all (fun v =>
        beqVec s v || !trieGet tr (vadd (vneg s) (vneg v))))

theorem checkTrieEquivariant_sound {seeds xs : List (Vec F3 6)}
    (h : checkTrieEquivariant seeds xs = true) :
    IsNodup xs ∧
    ∀ s, s ∈ seeds → ∀ v, v ∈ xs → s = v ∨ vadd (vneg s) (vneg v) ∉ xs := by
  simp only [checkTrieEquivariant] at h
  cases hbuild : buildTrieNodup xs with
  | none => rw [hbuild] at h; cases h
  | some tr =>
    rw [hbuild] at h
    rcases buildTrieNodup_some hbuild with ⟨hnod, htrie⟩
    have hseeds := List.all_eq_true.mp h
    refine ⟨hnod, ?_⟩
    intro s hs v hv
    have hpair := List.all_eq_true.mp (hseeds s hs) v hv
    cases hsb : beqVec s v with
    | true => exact Or.inl ((beqVec_iff s v).mp hsb)
    | false =>
      rw [hsb, Bool.false_or] at hpair
      apply Or.inr
      intro hmem
      have ht : trieGet tr (vadd (vneg s) (vneg v)) = true := (htrie _).mpr hmem
      rw [ht] at hpair
      cases hpair

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem seedCapTrieCheck112_true : checkTrieEquivariant seeds112 cap6_112 = true := rfl

/-- **Theorem 4 (Calderbank–Fishburn / Hill 112-Cap in `F_3^6`)**:
    `cap6_112` is an explicit duplicate-free Cap Set in `F_3^6` of size `112`
    (`112^(1/6) = 2.195823...`). -/
theorem cap6_112_isCapSet : IsCapSet cap6_112 ∧ cap6_112.length = 112 := by
  rcases checkTrieEquivariant_sound seedCapTrieCheck112_true with ⟨hnod, hseeds⟩
  refine ⟨⟨hnod, ?_⟩, cap6_112_length⟩
  intro x hx y hy z hz hsum
  have hx_orb : ∃ s, s ∈ seeds112 ∧ ∃ k, k ≤ 13 ∧ x = iterT6 k s := by
    simp only [cap6_112, List.mem_flatMap] at hx
    rcases hx with ⟨s, hs, horb⟩
    rcases (mem_buildOrbit_iff 14 s x).mp horb with ⟨k, hk14, hxeq⟩
    exact ⟨s, hs, k, by omega, hxeq⟩
  rcases hx_orb with ⟨s, hs, k, hkle, rfl⟩
  let m := 14 - k
  have hmk : m + k = 14 := by omega
  have hrot : vadd (vadd s (iterT6 m y)) (iterT6 m z) = vzero 6 := by
    have h1 := congrArg (iterT6 m) hsum
    rw [iterT6_vadd, iterT6_vadd, iterT6_vzero, ← iterT6_add m k s, hmk, iterT6_14_id] at h1
    exact h1
  have hy' : iterT6 m y ∈ cap6_112 := iterT6_closed_cap112 m y hy
  have hz' : iterT6 m z ∈ cap6_112 := iterT6_closed_cap112 m z hz
  have hz'_eq : iterT6 m z = vadd (vneg s) (vneg (iterT6 m y)) :=
    neg_sum_eq_of_vsum_zero hrot
  cases hseeds s hs (iterT6 m y) hy' with
  | inl hsy =>
    have hxy : iterT6 k s = y := by
      apply iterT6_inj m
      rw [← iterT6_add m k s, hmk, iterT6_14_id]
      exact hsy
    subst hxy
    have hzx : z = iterT6 k s := eq_of_vsum_zero_left hsum
    exact ⟨rfl, hzx.symm⟩
  | inr hnot =>
    exact False.elim (hnot (hz'_eq ▸ hz'))

/-! ### Finishing Sharp `n = 3` Optimality (`|A| ≤ 9`): `360 ≤ 338` Convexity Double-Counting -/

theorem sum_three_partition_pairs {s0 s1 s2 : Nat}
    (h0 : s0 ≤ 4) (h1 : s1 ≤ 4) (h2 : s2 ≤ 4) (hsum : s0 + s1 + s2 = 10) :
    s0 * (s0 - 1) + s1 * (s1 - 1) + s2 * (s2 - 1) ≤ 26 := by
  match s0 with
  | 0 | 1 | 2 | 3 | 4 =>
    match s1 with
    | 0 | 1 | 2 | 3 | 4 =>
      match s2 with
      | 0 | 1 | 2 | 3 | 4 => revert hsum; decide
      | _ + 5 => omega
    | _ + 5 => omega
  | _ + 5 => omega

theorem sumNat_zero {α : Type} (xs : List α) : sumNat xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => simp [sumNat, ih]

theorem sumNat_const {α : Type} (xs : List α) (K : Nat) :
    sumNat xs (fun _ => K) = xs.length * K := by
  induction xs with
  | nil => simp [sumNat]
  | cons _ rest ih =>
    simp only [sumNat, List.length_cons, ih, Nat.succ_mul]
    omega

theorem filter_three_partition_length {α : Type} (xs : List α) (f : α → F3) :
    (xs.filter (fun v => decide (f v = F3.z0))).length +
    (xs.filter (fun v => decide (f v = F3.z1))).length +
    (xs.filter (fun v => decide (f v = F3.z2))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter, List.length_cons]
    cases f x
    · have d0 : decide (F3.z0 = F3.z0) = true := rfl
      have d1 : decide (F3.z0 = F3.z1) = false := rfl
      have d2 : decide (F3.z0 = F3.z2) = false := rfl
      rw [d0, d1, d2]; simp only [List.length_cons]; omega
    · have d0 : decide (F3.z1 = F3.z0) = false := rfl
      have d1 : decide (F3.z1 = F3.z1) = true := rfl
      have d2 : decide (F3.z1 = F3.z2) = false := rfl
      rw [d0, d1, d2]; simp only [List.length_cons]; omega
    · have d0 : decide (F3.z2 = F3.z0) = false := rfl
      have d1 : decide (F3.z2 = F3.z1) = false := rfl
      have d2 : decide (F3.z2 = F3.z2) = true := rfl
      rw [d0, d1, d2]; simp only [List.length_cons]; omega

/-- Number of distinct ordered pairs `(u, v)` in a Nodup list `S` equals `S.length * (S.length - 1)`. -/
def countDistinctPairs {α : Type} [DecidableEq α] (S : List α) : Nat :=
  sumNat S (fun u => (S.filter (fun v => decide (u ≠ v))).length)

theorem filter_ne_length_of_mem {α : Type} [DecidableEq α] (u : α) :
    ∀ {S : List α}, IsNodup S → u ∈ S →
      (S.filter (fun v => decide (u ≠ v))).length = S.length - 1
  | [], _, h => by cases h
  | x :: xs, IsNodup.cons hnot hnod, hmem => by
    simp only [List.filter, List.length_cons]
    by_cases hux : u = x
    · subst hux
      have hd : decide (u ≠ u) = false := decide_eq_false (fun h => h rfl)
      rw [hd]
      dsimp only
      have hall : xs.filter (fun v => decide (u ≠ v)) = xs := by
        clear hmem hnod hd
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          have huy : u ≠ y := fun heq => hnot (heq ▸ List.Mem.head ys)
          have hnot' : u ∉ ys := fun hm => hnot (List.Mem.tail y hm)
          simp only [List.filter, decide_eq_true huy, ihy hnot']
      rw [hall]
      omega
    · have hd : decide (u ≠ x) = true := decide_eq_true hux
      rw [hd]
      cases hmem with
      | head => exact False.elim (hux rfl)
      | tail _ hm =>
        have ih := filter_ne_length_of_mem u hnod hm
        have hpos : xs.length ≥ 1 := by cases xs with | nil => cases hm | cons _ _ => simp
        simp only [List.length_cons]
        omega

theorem countDistinctPairs_eq {α : Type} [DecidableEq α] (S : List α) (hnod : IsNodup S) :
    countDistinctPairs S = S.length * (S.length - 1) := by
  unfold countDistinctPairs
  rw [sumNat_congr S (fun u hu => filter_ne_length_of_mem u hnod hu)]
  exact sumNat_const S (S.length - 1)

theorem sumNat_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumNat xs (fun x => sumNat ys (fun y => f x y)) =
    sumNat ys (fun y => sumNat xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    have hz : sumNat ys (fun _ => 0) = 0 := by
      induction ys with | nil => rfl | cons _ _ ihy => simp [sumNat, ihy]
    exact hz.symm
  | cons x rest ih =>
    simp only [sumNat, ih]
    clear ih
    induction ys with
    | nil => rfl
    | cons y yrest ihy =>
      simp only [sumNat, ← ihy]
      omega

def allPlanes39 : List (Vec F3 3 × F3) :=
  normals3.flatMap (fun n => [(n, F3.z0), (n, F3.z1), (n, F3.z2)])

/-- Every distinct pair `(u, v)` in `F_3^3` lies in **exactly 4** of the 39 affine planes! -/
def fourPlanesPerPairBool : Bool :=
  (allVecs 3).all (fun u =>
    (allVecs 3).all (fun v =>
      decide (u ≠ v →
        (allPlanes39.filter (fun nc => decide (dot nc.1 u = nc.2 ∧ dot nc.1 v = nc.2))).length = 4)))

theorem fourPlanesPerPair_true : fourPlanesPerPairBool = true := by decide

theorem sumNat_indicator_eq_filter_length {α : Type} (xs : List α) (p : α → Bool) :
    sumNat xs (fun x => if p x then 1 else 0) = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumNat, List.filter]
    cases p x <;> simp [ih, Nat.add_comm]

theorem isNodup_take {α : Type} : ∀ (k : Nat) {xs : List α}, IsNodup xs → IsNodup (xs.take k)
  | 0, _, _ => IsNodup.nil
  | _ + 1, [], _ => IsNodup.nil
  | k + 1, x :: xs, IsNodup.cons hnot hnod => by
    simp only [List.take]
    apply IsNodup.cons
    · intro hm
      exact hnot (List.mem_of_mem_take hm)
    · exact isNodup_take k hnod

/-- **Sharp `n = 3` Extremal Upper Bound**: Every Cap Set in `F_3^3` has size `≤ 9`
    (matching our explicit 9-Cap `cap3_opt`!). -/
theorem capset_dim3_max (A : List (Vec F3 3)) (hA : IsCapSet A) : A.length ≤ 9 := by
  apply Nat.le_of_not_lt
  intro hgt -- Suppose `A.length ≥ 10`
  let B := A.take 10
  have hB_len : B.length = 10 := by
    rw [List.length_take]
    omega
  have hB_nod : IsNodup B := isNodup_take 10 hA.1
  have hB_cap : IsCapSet B := by
    refine ⟨hB_nod, ?_⟩
    intro x hx y hy z hz hsum
    exact hA.2 x (List.mem_of_mem_take hx)
               y (List.mem_of_mem_take hy)
               z (List.mem_of_mem_take hz) hsum
  -- Count incidences `(plane, u, v)` with `u, v ∈ B`, `u ≠ v`, and `u, v ∈ plane`:
  let inc (nc : Vec F3 3 × F3) (u v : Vec F3 3) : Nat :=
    if decide (u ≠ v ∧ dot nc.1 u = nc.2 ∧ dot nc.1 v = nc.2) then 1 else 0
  -- 1. Summing over `(u, v)` first gives `90 * 4 = 360`:
  have h_by_pairs :
      sumNat B (fun u => sumNat B (fun v => sumNat allPlanes39 (fun nc => inc nc u v))) = 360 := by
    have h4all := fourPlanesPerPair_true
    simp only [fourPlanesPerPairBool, List.all_eq_true, decide_eq_true_eq] at h4all
    have hinner : ∀ u, u ∈ B →
        sumNat B (fun v => sumNat allPlanes39 (fun nc => inc nc u v)) =
        (B.filter (fun v => decide (u ≠ v))).length * 4 := by
      intro u _
      -- Compare `inc nc u v` depending on `u = v` vs `u ≠ v`:
      have hpt : ∀ v, v ∈ B →
          sumNat allPlanes39 (fun nc => inc nc u v) =
          (if decide (u ≠ v) then 4 else 0) := by
        intro v _
        by_cases huv : u = v
        · subst huv
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hz : ∀ nc, nc ∈ allPlanes39 → inc nc u u = 0 := by
            intro nc _; simp [inc]
          rw [sumNat_congr allPlanes39 hz]
          exact sumNat_zero allPlanes39
        · simp only [decide_eq_true huv, ↓reduceIte]
          have heq1 : ∀ nc, nc ∈ allPlanes39 →
              inc nc u v = (if decide (dot nc.1 u = nc.2 ∧ dot nc.1 v = nc.2) then 1 else 0) := by
            intro nc _; simp [inc, huv]
          rw [sumNat_congr allPlanes39 heq1, sumNat_indicator_eq_filter_length]
          exact h4all u (mem_allVecs u) v (mem_allVecs v) huv
      rw [sumNat_congr B hpt]
      have hmul4 :
          sumNat B (fun v => if decide (u ≠ v) then 4 else 0) =
          4 * sumNat B (fun v => if decide (u ≠ v) then 1 else 0) := by
        rw [sumNat_mul_left]
        apply sumNat_congr
        intro v _
        cases decide (u ≠ v) <;> rfl
      rw [hmul4, sumNat_indicator_eq_filter_length, Nat.mul_comm]
    rw [sumNat_congr B hinner]
    -- Pull `* 4` out:
    have hp4 :
        sumNat B (fun u => (B.filter (fun v => decide (u ≠ v))).length * 4) =
        4 * countDistinctPairs B := by
      unfold countDistinctPairs
      rw [sumNat_mul_left]
      exact sumNat_congr B (fun _ _ => Nat.mul_comm _ 4)
    rw [hp4, countDistinctPairs_eq B hB_nod, hB_len]
  -- 2. Summing over `allPlanes39` first gives `≤ 13 * 26 = 338`:
  have h_by_planes :
      sumNat allPlanes39 (fun nc => sumNat B (fun u => sumNat B (fun v => inc nc u v))) ≤ 338 := by
    -- For any single plane `nc`, `sumNat B u (sumNat B v (inc nc u v)) = s * (s - 1)` where
    -- `s = (B.filter (dot nc.1 · = nc.2)).length`:
    have hplane_count : ∀ nc : Vec F3 3 × F3,
        sumNat B (fun u => sumNat B (fun v => inc nc u v)) =
        (B.filter (fun v => decide (dot nc.1 v = nc.2))).length *
          ((B.filter (fun v => decide (dot nc.1 v = nc.2))).length - 1) := by
      intro nc
      let P := B.filter (fun v => decide (dot nc.1 v = nc.2))
      have hP_nod : IsNodup P := isNodup_filter _ hB_nod
      rw [← countDistinctPairs_eq P hP_nod]
      unfold countDistinctPairs
      -- Restrict outer and inner sums from `B` to `P`:
      have hsplit_sum {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat)
          (h0 : ∀ x, x ∈ xs → p x = false → f x = 0) :
          sumNat xs f = sumNat (xs.filter p) f := by
        induction xs with
        | nil => rfl
        | cons x rest ih =>
          simp only [sumNat, List.filter]
          cases hpx : p x with
          | true => simp only [sumNat, ih (fun y hy => h0 y (List.Mem.tail x hy))]
          | false =>
            rw [h0 x (List.Mem.head rest) hpx, Nat.zero_add]
            exact ih (fun y hy => h0 y (List.Mem.tail x hy))
      rw [hsplit_sum B (fun u => decide (dot nc.1 u = nc.2))]
      · apply sumNat_congr
        intro u huP
        have hu_dot : dot nc.1 u = nc.2 := of_decide_eq_true (List.mem_filter.mp huP).2
        rw [hsplit_sum B (fun v => decide (dot nc.1 v = nc.2))]
        · rw [← sumNat_indicator_eq_filter_length]
          apply sumNat_congr
          intro v hvP
          have hv_dot : dot nc.1 v = nc.2 := of_decide_eq_true (List.mem_filter.mp hvP).2
          simp [inc, hu_dot, hv_dot]
        · intro v _ hv_false
          have hv_ne : dot nc.1 v ≠ nc.2 := of_decide_eq_false hv_false
          simp [inc, hv_ne]
      · intro u _ hu_false
        have hu_ne : dot nc.1 u ≠ nc.2 := of_decide_eq_false hu_false
        have hz : ∀ v, v ∈ B → inc nc u v = 0 := by intro v _; simp [inc, hu_ne]
        rw [sumNat_congr B hz]
        exact sumNat_zero B
    -- Group `allPlanes39` by the 13 normal directions in `normals3`:
    have hflat : ∀ (ns : List (Vec F3 3)),
        (∀ n, n ∈ ns → n ∈ normals3) →
        sumNat (ns.flatMap (fun n => [(n, F3.z0), (n, F3.z1), (n, F3.z2)]))
          (fun nc => sumNat B (fun u => sumNat B (fun v => inc nc u v))) ≤
        26 * ns.length := by
      intro ns hns
      induction ns with
      | nil => simp [sumNat]
      | cons n rest ih =>
        simp only [List.flatMap_cons, sumNat_append, List.length_cons]
        have hn_mem : n ∈ normals3 := hns n (List.Mem.head rest)
        have ih_le := ih (fun m hm => hns m (List.Mem.tail n hm))
        let s0 := (B.filter (fun v => decide (dot n v = F3.z0))).length
        let s1 := (B.filter (fun v => decide (dot n v = F3.z1))).length
        let s2 := (B.filter (fun v => decide (dot n v = F3.z2))).length
        have hcur :
            sumNat [(n, F3.z0), (n, F3.z1), (n, F3.z2)]
              (fun nc => sumNat B (fun u => sumNat B (fun v => inc nc u v))) =
            s0 * (s0 - 1) + s1 * (s1 - 1) + s2 * (s2 - 1) := by
          simp only [sumNat, hplane_count]
          change s0 * (s0 - 1) + (s1 * (s1 - 1) + (s2 * (s2 - 1) + 0)) =
            s0 * (s0 - 1) + s1 * (s1 - 1) + s2 * (s2 - 1)
          omega
        rw [hcur]
        have hs0 : s0 ≤ 4 := plane_capset_le_four B hB_cap n hn_mem F3.z0
        have hs1 : s1 ≤ 4 := plane_capset_le_four B hB_cap n hn_mem F3.z1
        have hs2 : s2 ≤ 4 := plane_capset_le_four B hB_cap n hn_mem F3.z2
        have hpart : s0 + s1 + s2 = 10 := by
          rw [← hB_len]
          exact filter_three_partition_length B (dot n)
        have h26 := sum_three_partition_pairs hs0 hs1 hs2 hpart
        omega
    have h13 := hflat normals3 (fun n hn => hn)
    have hlen13 : normals3.length = 13 := rfl
    rw [hlen13] at h13
    exact h13
  -- 3. Swap sums to equate 360 and ≤ 338:
  have hswap :
      sumNat B (fun u => sumNat B (fun v => sumNat allPlanes39 (fun nc => inc nc u v))) =
      sumNat allPlanes39 (fun nc => sumNat B (fun u => sumNat B (fun v => inc nc u v))) := by
    have hs1 :
        sumNat B (fun u => sumNat B (fun v => sumNat allPlanes39 (fun nc => inc nc u v))) =
        sumNat B (fun u => sumNat allPlanes39 (fun nc => sumNat B (fun v => inc nc u v))) :=
      sumNat_congr B (fun u _ => sumNat_comm B allPlanes39 (fun v nc => inc nc u v))
    rw [hs1, sumNat_comm B allPlanes39]
  omega

/-! ### Zero-Cast Vector Prepending, Cartesian Product, and `112^t` Tensor Power Family -/

/-- Prepend `Vec F3 k` onto `Vec F3 N`, producing `Vec F3 (N + k)` with ZERO `Eq.rec` casts! -/
def vprepend {N : Nat} : {k : Nat} → Vec F3 k → Vec F3 N → Vec F3 (N + k)
  | 0, Vec.nil, w => w
  | _ + 1, Vec.cons a u, w => Vec.cons a (vprepend u w)

theorem vprepend_zero (N : Nat) :
    ∀ (k : Nat), vprepend (vzero k) (vzero N) = vzero (N + k)
  | 0 => rfl
  | k + 1 => congrArg (Vec.cons F3.z0) (vprepend_zero N k)

theorem vprepend_vadd {N : Nat} :
    ∀ {k : Nat} (u1 u2 : Vec F3 k) (w1 w2 : Vec F3 N),
      vprepend (vadd u1 u2) (vadd w1 w2) = vadd (vprepend u1 w1) (vprepend u2 w2)
  | 0, Vec.nil, Vec.nil, _, _ => rfl
  | _ + 1, Vec.cons a1 u1, Vec.cons a2 u2, w1, w2 => by
    simp only [vadd, vprepend, vprepend_vadd u1 u2 w1 w2]

theorem vprepend_inj {N : Nat} :
    ∀ {k : Nat} {u1 u2 : Vec F3 k} {w1 w2 : Vec F3 N},
      vprepend u1 w1 = vprepend u2 w2 → u1 = u2 ∧ w1 = w2
  | 0, Vec.nil, Vec.nil, _, _, h => ⟨rfl, h⟩
  | _ + 1, Vec.cons a1 u1, Vec.cons a2 u2, w1, w2, h => by
    rcases vec_cons_inj h with ⟨ha, hrest⟩
    rcases vprepend_inj hrest with ⟨hu, hw⟩
    exact ⟨ha ▸ hu ▸ rfl, hw⟩

def prodCap {N k : Nat} (A : List (Vec F3 N)) (B : List (Vec F3 k)) : List (Vec F3 (N + k)) :=
  A.flatMap (fun w => B.map (fun u => vprepend u w))

theorem prodCap_length {N k : Nat} (A : List (Vec F3 N)) (B : List (Vec F3 k)) :
    (prodCap A B).length = A.length * B.length := by
  unfold prodCap
  induction A with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
      Nat.succ_mul]
    omega

theorem isNodup_prodCap {N k : Nat} {A : List (Vec F3 N)} {B : List (Vec F3 k)}
    (hA : IsNodup A) (hB : IsNodup B) : IsNodup (prodCap A B) := by
  unfold prodCap
  induction hA with
  | nil => exact IsNodup.nil
  | cons hnot hnod ih =>
    rename_i w ws
    simp only [List.flatMap_cons]
    have hhead : IsNodup (B.map (fun u => vprepend u w)) :=
      isNodup_map (fun _ _ h => (vprepend_inj h).1) hB
    apply isNodup_append hhead ih
    intro z hz1 hz2
    rcases List.mem_map.mp hz1 with ⟨u1, _, rfl⟩
    rcases List.mem_flatMap.mp hz2 with ⟨w2, hw2, hm2⟩
    rcases List.mem_map.mp hm2 with ⟨u2, _, heq⟩
    have hw_eq : w2 = w := (vprepend_inj heq).2
    exact hnot (hw_eq ▸ hw2)

/-- **Cartesian Product Theorem (`capset_product`)**:
    If `A ⊆ F_3^N` and `B ⊆ F_3^k` are Cap Sets, then `prodCap A B ⊆ F_3^{N + k}` is a Cap Set
    of size `|A| * |B|`. -/
theorem capset_product {N k : Nat} {A : List (Vec F3 N)} {B : List (Vec F3 k)}
    (hA : IsCapSet A) (hB : IsCapSet B) :
    IsCapSet (prodCap A B) ∧ (prodCap A B).length = A.length * B.length := by
  refine ⟨⟨isNodup_prodCap hA.1 hB.1, ?_⟩, prodCap_length A B⟩
  intro x hx y hy z hz hsum
  simp only [prodCap, List.mem_flatMap, List.mem_map] at hx hy hz
  rcases hx with ⟨w1, hw1, u1, hu1, rfl⟩
  rcases hy with ⟨w2, hw2, u2, hu2, rfl⟩
  rcases hz with ⟨w3, hw3, u3, hu3, rfl⟩
  rw [← vprepend_vadd, ← vprepend_vadd, ← vprepend_zero N k] at hsum
  rcases vprepend_inj hsum with ⟨hsum_u, hsum_w⟩
  rcases hB.2 u1 hu1 u2 hu2 u3 hu3 hsum_u with ⟨rfl, rfl⟩
  rcases hA.2 w1 hw1 w2 hw2 w3 hw3 hsum_w with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

/-- Iterated tensor-power Cap Set `cap112Power t ⊆ F_3^{6 * t}` of exact size `112^t`! -/
def cap112Power : (t : Nat) → List (Vec F3 (6 * t))
  | 0 => [Vec.nil]
  | t + 1 => prodCap (cap112Power t) cap6_112

theorem cap112Power_isCapSet :
    ∀ t : Nat, IsCapSet (cap112Power t) ∧ (cap112Power t).length = 112 ^ t
  | 0 => by
    refine ⟨⟨IsNodup.cons (fun h => by cases h) IsNodup.nil, ?_⟩, rfl⟩
    intro x hx y hy z hz _
    cases hx with
    | head =>
      cases hy with
      | head =>
        cases hz with
        | head => exact ⟨rfl, rfl⟩
        | tail _ h => cases h
      | tail _ h => cases h
    | tail _ h => cases h
  | t + 1 => by
    rcases cap112Power_isCapSet t with ⟨hcap_t, hlen_t⟩
    rcases cap6_112_isCapSet with ⟨hcap6, hlen6⟩
    rcases capset_product hcap_t hcap6 with ⟨hprod_cap, hprod_len⟩
    refine ⟨hprod_cap, ?_⟩
    simp only [cap112Power]
    rw [hprod_len, hlen_t, hlen6, Nat.pow_succ]

/-! ### Grand Synthesis: Bidirectional Asymptotic Cap Set Sandwich Theorem -/

/-- **Grand Synthesis Theorem (`capset_bidirectional_sandwich`)**:
    In every dimension `6 * t` (`t : Nat`), the Cap Set problem over `F_3^{6t}` satisfies:
      1. **Constructive Exponential Lower Bound**: `cap112Power t ⊆ F_3^{6t}` is an explicit
         Cap Set of size `112^t` (`= (112^(1/6))^{6t} ≈ 2.195823^{6t}`).
      2. **Universal Exponential Upper Bound (*Annals of Mathematics*, 2017)**: Every Cap Set
         `A ⊆ F_3^{6t}` satisfies `|A| * 6953815548190681^{6t} ≤ 3 * 19158489294939613^{6t}`
         (`≤ 3 * 2.755104613025^{6t}`). -/
theorem capset_bidirectional_sandwich (t : Nat) :
    (∃ C : List (Vec F3 (6 * t)), IsCapSet C ∧ C.length = 112 ^ t) ∧
    (∀ A : List (Vec F3 (6 * t)), IsCapSet A →
      A.length * 6953815548190681 ^ (6 * t) ≤ 3 * 19158489294939613 ^ (6 * t)) :=
  ⟨⟨cap112Power t, cap112Power_isCapSet t⟩,
   fun A hA => capset_bound_12digits A hA⟩

end FieldsCapSet

