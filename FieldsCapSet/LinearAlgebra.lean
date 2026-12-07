/-
  FieldsCapSet/LinearAlgebra.lean
  ===============================
  Constructive, Fin-free finite-dimensional linear algebra over F_3:
    1. Dot product, scalar/vector operations, and Hamming weight on `Vec F3 s`.
    2. Lemma A (`kernel_hamming_bound`): Every homogeneous linear system of `r` equations
       in `s` variables over F_3 admits a solution `c` of Hamming weight `≥ s - r`.
    3. Lemma B (`diagonal_rank_bound`): If a non-vanishing diagonal matrix on a Nodup list `pts`
       admits a rank-1 decomposition of length `K`, then `pts.length ≤ K`.
-/
import FieldsCapSet.F3Vec

namespace FieldsCapSet

/-! ### Vector space algebra and dot product on `Vec F3 s` -/

def weight : {s : Nat} → Vec F3 s → Nat
  | 0, Vec.nil => 0
  | _ + 1, Vec.cons a u => (if a = F3.z0 then 0 else 1) + weight u

theorem weight_vones (s : Nat) : weight (vones s) = s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [vones, weight, ih]
    have hz : (if F3.z1 = F3.z0 then 0 else 1) = 1 := rfl
    omega

def dot : {s : Nat} → Vec F3 s → Vec F3 s → F3
  | 0, Vec.nil, Vec.nil => F3.z0
  | _ + 1, Vec.cons a u, Vec.cons b v => a * b + dot u v

theorem dot_vzero_left {s : Nat} (c : Vec F3 s) : dot (vzero s) c = F3.z0 := by
  induction c with
  | nil => rfl
  | cons b v ih => simp [vzero, dot, F3.zero_mul, F3.zero_add, ih]

theorem dot_vadd_left {s : Nat} (u v c : Vec F3 s) :
    dot (vadd u v) c = dot u c + dot v c := by
  induction u with
  | nil => cases v; cases c; rfl
  | cons a u ih =>
    cases v with
    | cons b v =>
      cases c with
      | cons x c =>
        simp only [vadd, dot, F3.right_distrib, ih]
        cases (a * x) <;> cases (b * x) <;> cases (dot u c) <;> cases (dot v c) <;> rfl

theorem dot_vsmul_left {s : Nat} (k : F3) (u c : Vec F3 s) :
    dot (vsmul k u) c = k * dot u c := by
  induction u with
  | nil => cases c; simp [vsmul, dot, F3.mul_zero]
  | cons a u ih =>
    cases c with
    | cons x c =>
      simp only [vsmul, dot, F3.left_distrib, F3.mul_assoc, ih]

/-! ### Head/tail extraction for homogeneous linear systems -/

theorem vec_eta {s : Nat} (v : Vec F3 (s + 1)) : v = Vec.cons (vhead v) (vtail v) := by
  cases v; rfl

/-- Find the first equation with non-zero leading coefficient, returning
    `(pivotHead, pivotTail, remainingEquations)`. -/
def extractPivot {s : Nat} :
    List (Vec F3 (s + 1)) → Option (F3 × Vec F3 s × List (Vec F3 (s + 1)))
  | [] => none
  | Vec.cons a u :: rest =>
    if a = F3.z0 then
      match extractPivot rest with
      | none => none
      | some (p0, ptail, rem) => some (p0, ptail, Vec.cons a u :: rem)
    else
      some (a, u, rest)

theorem extractPivot_none {s : Nat} :
    ∀ {eqs : List (Vec F3 (s + 1))}, extractPivot eqs = none →
      ∀ v, v ∈ eqs → vhead v = F3.z0
  | [], _, v, hv => by cases hv
  | Vec.cons a u :: rest, hnone, v, hv => by
    simp only [extractPivot] at hnone
    split at hnone
    · rename_i ha0
      split at hnone
      · rename_i hrest
        cases hv with
        | head => exact ha0
        | tail _ hmem => exact extractPivot_none hrest v hmem
      · cases hnone
    · cases hnone

theorem extractPivot_some_nonzero {s : Nat} :
    ∀ {eqs : List (Vec F3 (s + 1))} {p0 : F3} {ptail : Vec F3 s} {rem : List (Vec F3 (s + 1))},
      extractPivot eqs = some (p0, ptail, rem) → p0 ≠ F3.z0
  | [], _, _, _, h => by cases h
  | Vec.cons a u :: rest, p0, ptail, rem, h => by
    simp only [extractPivot] at h
    split at h
    · split at h
      · cases h
      · rename_i q0 qtail qrem heq
        injection h with htuple
        injection htuple with hp0 _
        rw [← hp0]
        exact extractPivot_some_nonzero heq
    · rename_i hne
      injection h with htuple
      injection htuple with hp0 _
      rw [← hp0]
      exact hne

theorem extractPivot_some_length {s : Nat} :
    ∀ {eqs : List (Vec F3 (s + 1))} {p0 : F3} {ptail : Vec F3 s} {rem : List (Vec F3 (s + 1))},
      extractPivot eqs = some (p0, ptail, rem) → eqs.length = rem.length + 1
  | [], _, _, _, h => by cases h
  | Vec.cons a u :: rest, p0, ptail, rem, h => by
    simp only [extractPivot] at h
    split at h
    · split at h
      · cases h
      · rename_i q0 qtail qrem heq
        injection h with htuple
        injection htuple with _ h2
        injection h2 with _ hrem
        rw [← hrem]
        simp only [List.length_cons, extractPivot_some_length heq]
    · injection h with htuple
      injection htuple with _ h2
      injection h2 with _ hrem
      rw [← hrem]
      rfl

theorem extractPivot_some_mem {s : Nat} :
    ∀ {eqs : List (Vec F3 (s + 1))} {p0 : F3} {ptail : Vec F3 s} {rem : List (Vec F3 (s + 1))},
      extractPivot eqs = some (p0, ptail, rem) →
      ∀ v, v ∈ eqs → v = Vec.cons p0 ptail ∨ v ∈ rem
  | [], _, _, _, h, _, hv => by cases hv
  | Vec.cons a u :: rest, p0, ptail, rem, h, v, hv => by
    simp only [extractPivot] at h
    split at h
    · split at h
      · cases h
      · rename_i q0 qtail qrem heq
        injection h with htuple
        injection htuple with hp0 h2
        injection h2 with hpt hrem
        subst hp0; subst hpt; subst hrem
        cases hv with
        | head => exact Or.inr (List.Mem.head qrem)
        | tail _ hmem =>
          cases extractPivot_some_mem heq v hmem with
          | inl hpiv => exact Or.inl hpiv
          | inr hqrem => exact Or.inr (List.Mem.tail _ hqrem)
    · injection h with htuple
      injection htuple with hp0 h2
      injection h2 with hpt hrem
      subst hp0; subst hpt; subst hrem
      cases hv with
      | head => exact Or.inl rfl
      | tail _ hmem => exact Or.inr hmem

/-! ### Lemma A: Kernel Hamming Weight Bound -/

/-- **Lemma A (Kernel Hamming Bound)**:
    For any `r` homogeneous linear equations `eqs` in `s` variables over F_3,
    there exists a vector `c : Vec F3 s` in the common kernel such that
    `weight c + eqs.length ≥ s` (equivalently `weight c ≥ s - r`). -/
theorem kernel_hamming_bound :
    ∀ (s : Nat) (eqs : List (Vec F3 s)),
      ∃ c : Vec F3 s, (∀ a, a ∈ eqs → dot a c = F3.z0) ∧ weight c + eqs.length ≥ s
  | 0, eqs =>
    ⟨Vec.nil,
     fun a _ => by cases a; rfl,
     by simp [weight]⟩
  | s + 1, eqs => by
    cases hpiv : extractPivot eqs with
    | none =>
      have hall0 := extractPivot_none hpiv
      let tails := eqs.map vtail
      obtain ⟨cs, hcs_ker, hcs_wt⟩ := kernel_hamming_bound s tails
      refine ⟨Vec.cons F3.z1 cs, ?_, ?_⟩
      · intro v hv
        rw [vec_eta v]
        simp only [dot]
        rw [hall0 v hv, F3.zero_mul, F3.zero_add]
        exact hcs_ker (vtail v) (List.mem_map_of_mem hv)
      · have hlen : tails.length = eqs.length := by simp [tails]
        simp only [weight]
        have hz1 : (if F3.z1 = F3.z0 then 0 else 1) = 1 := rfl
        rw [hz1]
        omega
    | some triple =>
      rcases triple with ⟨p0, ptail, rem⟩
      have hp0 : p0 ≠ F3.z0 := extractPivot_some_nonzero hpiv
      have hlen : eqs.length = rem.length + 1 := extractPivot_some_length hpiv
      have hmem := extractPivot_some_mem hpiv
      let elim (v : Vec F3 (s + 1)) : Vec F3 s :=
        vadd (vsmul (vhead v * (-(F3.inv p0))) ptail) (vtail v)
      let reduced := rem.map elim
      obtain ⟨cs, hcs_ker, hcs_wt⟩ := kernel_hamming_bound s reduced
      let c0 : F3 := (-(F3.inv p0)) * dot ptail cs
      refine ⟨Vec.cons c0 cs, ?_, ?_⟩
      · intro v hv
        cases hmem v hv with
        | inl heq =>
          subst heq
          simp only [dot]
          -- p0 * (-(inv p0) * dot ptail cs) + dot ptail cs = z0
          have hcalc : p0 * c0 + dot ptail cs = F3.z0 := by
            show p0 * (-(F3.inv p0) * dot ptail cs) + dot ptail cs = F3.z0
            rw [← F3.mul_assoc, F3.mul_neg, F3.mul_inv_cancel hp0, F3.neg_mul, F3.one_mul,
                F3.neg_add]
          exact hcalc
        | inr hrem =>
          have hred : dot (elim v) cs = F3.z0 :=
            hcs_ker (elim v) (List.mem_map_of_mem hrem)
          simp only [elim, dot_vadd_left, dot_vsmul_left] at hred
          rw [vec_eta v]
          simp only [dot]
          show vhead v * (-(F3.inv p0) * dot ptail cs) + dot (vtail v) cs = F3.z0
          rw [← F3.mul_assoc]
          exact hred
      · have hred_len : reduced.length = rem.length := by simp [reduced]
        simp only [weight]
        omega

/-! ### Connecting Lists of points to `Vec F3 pts.length` and Lemma B -/

def vecOfList {α : Type} (f : α → F3) : (pts : List α) → Vec F3 pts.length
  | [] => Vec.nil
  | x :: xs => Vec.cons (f x) (vecOfList f xs)

theorem vecOfList_congr {α : Type} (pts : List α) {f g : α → F3}
    (h : ∀ x, x ∈ pts → f x = g x) : vecOfList f pts = vecOfList g pts := by
  induction pts with
  | nil => rfl
  | cons x xs ih =>
    simp only [vecOfList]
    rw [h x (List.Mem.head xs), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem vecOfList_zero {α : Type} (pts : List α) {f : α → F3}
    (h : ∀ x, x ∈ pts → f x = F3.z0) : vecOfList f pts = vzero pts.length := by
  induction pts with
  | nil => rfl
  | cons x xs ih =>
    simp only [vecOfList, List.length_cons, vzero]
    rw [h x (List.Mem.head xs), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem vecOfList_add {α : Type} (pts : List α) (f g : α → F3) :
    vecOfList (fun x => f x + g x) pts = vadd (vecOfList f pts) (vecOfList g pts) := by
  induction pts with
  | nil => rfl
  | cons x xs ih => simp only [vecOfList, vadd, ih]

theorem vecOfList_smul {α : Type} (pts : List α) (k : F3) (f : α → F3) :
    vecOfList (fun x => k * f x) pts = vsmul k (vecOfList f pts) := by
  induction pts with
  | nil => rfl
  | cons x xs ih => simp only [vecOfList, vsmul, ih]

theorem dot_vecOfList_sumF3 {α β : Type} (pts : List α) (terms : List β)
    (g : β → α → F3) (c : Vec F3 pts.length) :
    dot (vecOfList (fun y => sumF3 terms (fun t => g t y)) pts) c =
    sumF3 terms (fun t => dot (vecOfList (g t) pts) c) := by
  induction terms with
  | nil =>
    simp only [sumF3]
    rw [vecOfList_zero pts (fun _ _ => rfl), dot_vzero_left]
  | cons t rest ih =>
    simp only [sumF3]
    rw [vecOfList_add, dot_vadd_left, ih]

/-- Pairwise distinctness of a List (self-contained `Nodup`). -/
inductive IsNodup {α : Type} : List α → Prop where
  | nil : IsNodup []
  | cons {x : α} {xs : List α} : (x ∉ xs) → IsNodup xs → IsNodup (x :: xs)

theorem isNodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, IsNodup xs → IsNodup (xs.filter p)
  | [], _ => IsNodup.nil
  | x :: xs, IsNodup.cons hnot hnodup => by
    simp only [List.filter]
    cases p x with
    | false => exact isNodup_filter p hnodup
    | true =>
      apply IsNodup.cons
      · intro hmem
        exact hnot (List.mem_filter.mp hmem).1
      · exact isNodup_filter p hnodup

/-- If `pts` is `IsNodup`, `d x ≠ 0` on `pts`, and `weight c ≥ 1`, then there is `x0 ∈ pts`
    whose diagonal row has non-zero dot product with `c`. -/
theorem exists_nonzero_diag_dot {α : Type} [DecidableEq α] :
    ∀ {pts : List α}, IsNodup pts → ∀ (c : Vec F3 pts.length) (d : α → F3),
      (∀ x, x ∈ pts → d x ≠ F3.z0) → weight c ≥ 1 →
      ∃ x0, x0 ∈ pts ∧ dot (vecOfList (fun y => if x0 = y then d x0 else F3.z0) pts) c ≠ F3.z0
  | [], _, Vec.nil, _, _, hwt => by simp [weight] at hwt
  | x :: xs, IsNodup.cons hnot hnodup, Vec.cons c0 cs, d, hd, hwt => by
    by_cases hc0 : c0 = F3.z0
    · subst hc0
      simp only [weight, ↓reduceIte, Nat.zero_add] at hwt
      obtain ⟨x0, hx0_mem, hx0_dot⟩ :=
        exists_nonzero_diag_dot hnodup cs d (fun y hy => hd y (List.Mem.tail x hy)) hwt
      refine ⟨x0, List.Mem.tail x hx0_mem, ?_⟩
      simp only [vecOfList, dot, F3.mul_zero, F3.zero_add]
      exact hx0_dot
    · refine ⟨x, List.Mem.head xs, ?_⟩
      simp only [vecOfList, dot, ↓reduceIte]
      have htail : vecOfList (fun y => if x = y then d x else F3.z0) xs = vzero xs.length := by
        apply vecOfList_zero
        intro y hy
        have hxy : x ≠ y := fun heq => hnot (heq ▸ hy)
        simp [hxy]
      rw [htail, dot_vzero_left, F3.add_zero]
      exact F3.mul_ne_zero (hd x (List.Mem.head xs)) hc0

/-- **Lemma B (Diagonal Matrix Slice/Rank Bound)**:
    Suppose `pts` is a duplicate-free list and on `pts × pts` a diagonal matrix with
    non-zero diagonal entries `d x ≠ 0` is expressed as a sum of `terms.length` rank-1 products:
      `sumF3 terms (fun uv => uv.1 x * uv.2 y) = if x = y then d x else z0`.
    Then `pts.length ≤ terms.length`. -/
theorem diagonal_rank_bound {α : Type} [DecidableEq α]
    (pts : List α) (hnodup : IsNodup pts)
    (d : α → F3) (hd : ∀ x, x ∈ pts → d x ≠ F3.z0)
    (terms : List ((α → F3) × (α → F3)))
    (hdecomp : ∀ x, x ∈ pts → ∀ y, y ∈ pts →
      sumF3 terms (fun uv => uv.1 x * uv.2 y) = (if x = y then d x else F3.z0)) :
    pts.length ≤ terms.length := by
  apply Nat.le_of_not_lt
  intro hgt
  let eqs : List (Vec F3 pts.length) := terms.map (fun uv => vecOfList uv.2 pts)
  have heqs_len : eqs.length = terms.length := by simp [eqs]
  obtain ⟨c, hc_ker, hc_wt⟩ := kernel_hamming_bound pts.length eqs
  have hwt1 : weight c ≥ 1 := by omega
  obtain ⟨x0, hx0_mem, hx0_ne⟩ := exists_nonzero_diag_dot hnodup c d hd hwt1
  -- Compute the same dot product via the rank-1 sum and obtain z0:
  have hvec_eq :
      vecOfList (fun y => if x0 = y then d x0 else F3.z0) pts =
      vecOfList (fun y => sumF3 terms (fun uv => uv.1 x0 * uv.2 y)) pts :=
    vecOfList_congr pts (fun y hy => (hdecomp x0 hx0_mem y hy).symm)
  have hzero : dot (vecOfList (fun y => sumF3 terms (fun uv => uv.1 x0 * uv.2 y)) pts) c = F3.z0 := by
    rw [dot_vecOfList_sumF3]
    apply sumF3_eq_zero
    intro uv huv
    rw [vecOfList_smul, dot_vsmul_left]
    have hker : dot (vecOfList uv.2 pts) c = F3.z0 :=
      hc_ker (vecOfList uv.2 pts) (List.mem_map_of_mem huv)
    rw [hker, F3.mul_zero]
  rw [hvec_eq] at hx0_ne
  exact hx0_ne hzero

end FieldsCapSet
