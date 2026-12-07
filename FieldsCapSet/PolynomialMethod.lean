/-
  FieldsCapSet/PolynomialMethod.lean
  ==================================
  Complete, self-contained formalization of the Croot–Lev–Pach / Ellenberg–Gijswijt
  Polynomial Method for the Cap Set Problem over F_3^n (*Annals of Mathematics*, 2017).
-/
import FieldsCapSet.LinearAlgebra

namespace FieldsCapSet

/-! ### Nodup combinatorics for finite sets represented as duplicate-free Lists -/

theorem isNodup_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, IsNodup xs → IsNodup (xs.map f)
  | [], _ => IsNodup.nil
  | x :: xs, IsNodup.cons hnot hnod => by
    simp only [List.map_cons]
    apply IsNodup.cons
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      exact hnot (hinj y x hfy ▸ hy)
    · exact isNodup_map hinj hnod

theorem isNodup_append {α : Type} :
    ∀ {xs ys : List α}, IsNodup xs → IsNodup ys → (∀ x, x ∈ xs → x ∉ ys) → IsNodup (xs ++ ys)
  | [], ys, _, hys, _ => hys
  | x :: xs, ys, IsNodup.cons hnot hxs, hys, hdisj => by
    simp only [List.cons_append]
    apply IsNodup.cons
    · intro hmem
      cases List.mem_append.mp hmem with
      | inl hx => exact hnot hx
      | inr hy => exact hdisj x (List.Mem.head xs) hy
    · exact isNodup_append hxs hys (fun z hz => hdisj z (List.Mem.tail x hz))

theorem isNodup_allVecs (n : Nat) : IsNodup (allVecs n) := by
  induction n with
  | zero => exact IsNodup.cons (fun h => by cases h) IsNodup.nil
  | succ n ih =>
    simp only [allVecs]
    have h0 : IsNodup ((allVecs n).map (Vec.cons F3.z0)) :=
      isNodup_map (fun _ _ h => (vec_cons_inj h).2) ih
    have h1 : IsNodup ((allVecs n).map (Vec.cons F3.z1)) :=
      isNodup_map (fun _ _ h => (vec_cons_inj h).2) ih
    have h2 : IsNodup ((allVecs n).map (Vec.cons F3.z2)) :=
      isNodup_map (fun _ _ h => (vec_cons_inj h).2) ih
    have h01 : IsNodup ((allVecs n).map (Vec.cons F3.z0) ++ (allVecs n).map (Vec.cons F3.z1)) := by
      apply isNodup_append h0 h1
      intro v hv0 hv1
      rcases List.mem_map.mp hv0 with ⟨u0, _, rfl⟩
      rcases List.mem_map.mp hv1 with ⟨u1, _, heq⟩
      exact absurd (vec_cons_inj heq).1 (by decide)
    apply isNodup_append h01 h2
    intro v hv01 hv2
    rcases List.mem_map.mp hv2 with ⟨u2, _, rfl⟩
    cases List.mem_append.mp hv01 with
    | inl hv0 =>
      rcases List.mem_map.mp hv0 with ⟨u0, _, heq⟩
      exact absurd (vec_cons_inj heq).1 (by decide)
    | inr hv1 =>
      rcases List.mem_map.mp hv1 with ⟨u1, _, heq⟩
      exact absurd (vec_cons_inj heq).1 (by decide)

def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ {ys : List α}, a ∈ ys → ys.length = (eraseFirst a ys).length + 1
  | [], h => by cases h
  | x :: xs, h => by
    simp only [eraseFirst]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte, List.length_cons]
      cases h with
      | head => exact False.elim (hxa rfl)
      | tail _ hmem => rw [length_eraseFirst_of_mem a hmem]

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a z : α} (hne : z ≠ a) :
    ∀ {ys : List α}, z ∈ ys → z ∈ eraseFirst a ys
  | [], h => by cases h
  | x :: xs, h => by
    simp only [eraseFirst]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      cases h with
      | head => exact False.elim (hne rfl)
      | tail _ hmem => exact hmem
    · simp only [hxa, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail x (mem_eraseFirst_of_ne hne hmem)

theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, IsNodup xs → ∀ {ys : List α}, (∀ x, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, IsNodup.cons hnot hnod, ys, hsub => by
    have hx : x ∈ ys := hsub x (List.Mem.head xs)
    have hlen := length_eraseFirst_of_mem x hx
    have hsub' : ∀ z, z ∈ xs → z ∈ eraseFirst x ys := by
      intro z hz
      have hzx : z ≠ x := fun heq => hnot (heq ▸ hz)
      exact mem_eraseFirst_of_ne hzx (hsub z (List.Mem.tail x hz))
    have ih := nodup_length_le hnod hsub'
    simp only [List.length_cons]
    omega

/-! ### Exponent degrees, duality, and low/high degree monomial counts -/

def deg : {n : Nat} → Vec F3 n → Nat
  | 0, Vec.nil => 0
  | _ + 1, Vec.cons e es => F3.toDeg e + deg es

def dualVec : {n : Nat} → Vec F3 n → Vec F3 n
  | 0, Vec.nil => Vec.nil
  | _ + 1, Vec.cons e es => Vec.cons (F3.dual e) (dualVec es)

theorem dualVec_involutive {n : Nat} (e : Vec F3 n) : dualVec (dualVec e) = e := by
  induction e with
  | nil => rfl
  | cons a es ih => simp [dualVec, F3.dual_involutive, ih]

theorem deg_dualVec_add {n : Nat} (e : Vec F3 n) : deg (dualVec e) + deg e = 2 * n := by
  induction e with
  | nil => rfl
  | cons a es ih =>
    rename_i m
    have ha : F3.toDeg (F3.dual a) + F3.toDeg a = 2 := F3.toDeg_dual_add a
    simp only [dualVec, deg]
    omega

/-- Monomials of degree ≤ ⌊2n/3⌋: their count `m_n = (lowExps n).length` governs the Cap Set bound. -/
def lowExps (n : Nat) : List (Vec F3 n) :=
  (allVecs n).filter (fun e => decide (deg e ≤ (2 * n) / 3))

/-- Monomials of degree > 2⌊2n/3⌋ + 1. -/
def highExps (n : Nat) : List (Vec F3 n) :=
  (allVecs n).filter (fun e => decide (deg e > 2 * ((2 * n) / 3) + 1))

/-- Monomials of degree ≤ 2⌊2n/3⌋ + 1. -/
def midExps (n : Nat) : List (Vec F3 n) :=
  (allVecs n).filter (fun e => decide (deg e ≤ 2 * ((2 * n) / 3) + 1))

theorem highExps_length_le_lowExps (n : Nat) :
    (highExps n).length ≤ (lowExps n).length := by
  have hnod_high : IsNodup (highExps n) :=
    isNodup_filter _ (isNodup_allVecs n)
  have hinj : ∀ x y : Vec F3 n, dualVec x = dualVec y → x = y := by
    intro x y h
    have h2 := congrArg dualVec h
    rw [dualVec_involutive, dualVec_involutive] at h2
    exact h2
  have hnod_map : IsNodup ((highExps n).map dualVec) := isNodup_map hinj hnod_high
  have hsub : ∀ v, v ∈ (highExps n).map dualVec → v ∈ lowExps n := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
    have hgt_bool : decide (deg e > 2 * ((2 * n) / 3) + 1) = true := (List.mem_filter.mp he).2
    have hgt : deg e > 2 * ((2 * n) / 3) + 1 := of_decide_eq_true hgt_bool
    have hsum : deg (dualVec e) + deg e = 2 * n := deg_dualVec_add e
    have hle : deg (dualVec e) ≤ (2 * n) / 3 := by omega
    exact List.mem_filter.mpr ⟨mem_allVecs (dualVec e), decide_eq_true hle⟩
  have hle_len := nodup_length_le hnod_map hsub
  rw [List.length_map] at hle_len
  exact hle_len

/-! ### Multivariate monomials and exact polynomial interpolation over F_3^n -/

def monom : {n : Nat} → Vec F3 n → Vec F3 n → F3
  | 0, Vec.nil, Vec.nil => F3.z1
  | _ + 1, Vec.cons e es, Vec.cons x xs => F3.powExp x e * monom es xs

/-- Exact 1D Lagrange/monomial coefficient extraction on F_3. -/
def coeff1 (g : F3 → F3) : F3 → F3
  | F3.z0 => g F3.z0
  | F3.z1 => F3.z2 * g F3.z1 + g F3.z2
  | F3.z2 => F3.z2 * g F3.z0 + F3.z2 * g F3.z1 + F3.z2 * g F3.z2

theorem coeff1_zero (e : F3) : coeff1 (fun _ => F3.z0) e = F3.z0 := by
  cases e <;> rfl

theorem coeff1_add (g1 g2 : F3 → F3) (e : F3) :
    coeff1 (fun x => g1 x + g2 x) e = coeff1 g1 e + coeff1 g2 e := by
  cases e <;> simp only [coeff1] <;>
    cases (g1 F3.z0) <;> cases (g1 F3.z1) <;> cases (g1 F3.z2) <;>
    cases (g2 F3.z0) <;> cases (g2 F3.z1) <;> cases (g2 F3.z2) <;> rfl

theorem coeff1_smul (k : F3) (g : F3 → F3) (e : F3) :
    coeff1 (fun x => k * g x) e = k * coeff1 g e := by
  cases e <;> simp only [coeff1] <;> cases k <;>
    cases (g F3.z0) <;> cases (g F3.z1) <;> cases (g F3.z2) <;> rfl

theorem coeff1_recon (g : F3 → F3) (x : F3) :
    (coeff1 g F3.z0 * F3.powExp x F3.z0 + coeff1 g F3.z1 * F3.powExp x F3.z1) +
      coeff1 g F3.z2 * F3.powExp x F3.z2 = g x := by
  simp only [coeff1]
  cases x <;> cases (g F3.z0) <;> cases (g F3.z1) <;> cases (g F3.z2) <;> rfl

/-- Exact n-variate monomial coefficient operator `coeffs n f : Vec F3 n → F3`. -/
def coeffs : (n : Nat) → (Vec F3 n → F3) → Vec F3 n → F3
  | 0, f, Vec.nil => f Vec.nil
  | n + 1, f, Vec.cons e0 es =>
    coeffs n (fun xs => coeff1 (fun x0 => f (Vec.cons x0 xs)) e0) es

theorem coeffs_zero : ∀ (n : Nat) (e : Vec F3 n), coeffs n (fun _ => F3.z0) e = F3.z0
  | 0, Vec.nil => rfl
  | n + 1, Vec.cons e0 es => by
    simp only [coeffs]
    have h0 : (fun _ : Vec F3 n => coeff1 (fun _ => F3.z0) e0) = (fun _ : Vec F3 n => F3.z0) := by
      funext _; exact coeff1_zero e0
    rw [h0]
    exact coeffs_zero n es

theorem coeffs_add : ∀ (n : Nat) (f g : Vec F3 n → F3) (e : Vec F3 n),
    coeffs n (fun x => f x + g x) e = coeffs n f e + coeffs n g e
  | 0, f, g, Vec.nil => rfl
  | n + 1, f, g, Vec.cons e0 es => by
    simp only [coeffs]
    have hfg :
        (fun xs => coeff1 (fun x0 => f (Vec.cons x0 xs) + g (Vec.cons x0 xs)) e0) =
        (fun xs => coeff1 (fun x0 => f (Vec.cons x0 xs)) e0 +
                   coeff1 (fun x0 => g (Vec.cons x0 xs)) e0) := by
      funext xs; exact coeff1_add _ _ e0
    rw [hfg]
    exact coeffs_add n _ _ es

theorem coeffs_smul : ∀ (n : Nat) (k : F3) (f : Vec F3 n → F3) (e : Vec F3 n),
    coeffs n (fun x => k * f x) e = k * coeffs n f e
  | 0, k, f, Vec.nil => rfl
  | n + 1, k, f, Vec.cons e0 es => by
    simp only [coeffs]
    have hkf :
        (fun xs => coeff1 (fun x0 => k * f (Vec.cons x0 xs)) e0) =
        (fun xs => k * coeff1 (fun x0 => f (Vec.cons x0 xs)) e0) := by
      funext xs; exact coeff1_smul k _ e0
    rw [hkf]
    exact coeffs_smul n k _ es

theorem eval_coeffs : ∀ (n : Nat) (f : Vec F3 n → F3) (x : Vec F3 n),
    sumF3 (allVecs n) (fun e => coeffs n f e * monom e x) = f x
  | 0, f, Vec.nil => by
    simp [allVecs, sumF3, coeffs, monom, F3.mul_one, F3.add_zero]
  | n + 1, f, Vec.cons x0 xs => by
    simp only [allVecs, sumF3_append, sumF3_map, coeffs, monom]
    have pull (e0 : F3) :
        sumF3 (allVecs n)
          (fun es => coeffs n (fun ys => coeff1 (fun y0 => f (Vec.cons y0 ys)) e0) es *
            (F3.powExp x0 e0 * monom es xs)) =
        coeff1 (fun y0 => f (Vec.cons y0 xs)) e0 * F3.powExp x0 e0 := by
      have hswap :
          (fun es => coeffs n (fun ys => coeff1 (fun y0 => f (Vec.cons y0 ys)) e0) es *
            (F3.powExp x0 e0 * monom es xs)) =
          (fun es => (coeffs n (fun ys => coeff1 (fun y0 => f (Vec.cons y0 ys)) e0) es *
            monom es xs) * F3.powExp x0 e0) := by
        funext es
        cases (coeffs n (fun ys => coeff1 (fun y0 => f (Vec.cons y0 ys)) e0) es) <;>
          cases (F3.powExp x0 e0) <;> cases (monom es xs) <;> rfl
      rw [hswap, ← sumF3_mul_right, eval_coeffs n]
    rw [pull F3.z0, pull F3.z1, pull F3.z2]
    exact coeff1_recon (fun y0 => f (Vec.cons y0 xs)) x0

/-! ### Functions supported on a list `A` and their degree-bounded subspace -/

def deltaFn {n : Nat} (a x : Vec F3 n) : F3 :=
  if x = a then F3.z1 else F3.z0

def evalAtList {n : Nat} : (pts : List (Vec F3 n)) → Vec F3 pts.length → Vec F3 n → F3
  | [], Vec.nil, _ => F3.z0
  | a :: as, Vec.cons c0 cs, x => c0 * deltaFn a x + evalAtList as cs x

theorem evalAtList_outside {n : Nat} :
    ∀ (pts : List (Vec F3 n)) (c : Vec F3 pts.length) (z : Vec F3 n),
      z ∉ pts → evalAtList pts c z = F3.z0
  | [], Vec.nil, _, _ => rfl
  | a :: as, Vec.cons c0 cs, z, hnot => by
    have hza : z ≠ a := fun heq => hnot (heq ▸ List.Mem.head as)
    have hzas : z ∉ as := fun hmem => hnot (List.Mem.tail a hmem)
    simp only [evalAtList, deltaFn, hza, ↓reduceIte, F3.mul_zero, F3.zero_add]
    exact evalAtList_outside as cs z hzas

theorem evalAtList_head {n : Nat} (a : Vec F3 n) (as : List (Vec F3 n))
    (hnot : a ∉ as) (c0 : F3) (cs : Vec F3 as.length) :
    evalAtList (a :: as) (Vec.cons c0 cs) a = c0 := by
  simp only [evalAtList, deltaFn, ↓reduceIte, F3.mul_one]
  rw [evalAtList_outside as cs a hnot, F3.add_zero]

theorem evalAtList_tail {n : Nat} (a : Vec F3 n) (as : List (Vec F3 n))
    (hnot : a ∉ as) (c0 : F3) (cs : Vec F3 as.length) (x : Vec F3 n) (hx : x ∈ as) :
    evalAtList (a :: as) (Vec.cons c0 cs) x = evalAtList as cs x := by
  have hxa : x ≠ a := fun heq => hnot (heq ▸ hx)
  simp only [evalAtList, deltaFn, hxa, ↓reduceIte, F3.mul_zero, F3.zero_add]

theorem filter_congr_on_mem {α : Type} (xs : List α) {p q : α → Bool}
    (h : ∀ x, x ∈ xs → p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter]
    rw [h x (List.Mem.head rest), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem support_length_evalAtList {n : Nat} :
    ∀ {pts : List (Vec F3 n)}, IsNodup pts → ∀ (c : Vec F3 pts.length),
      (pts.filter (fun x => decide (evalAtList pts c x ≠ F3.z0))).length = weight c
  | [], _, Vec.nil => rfl
  | a :: as, IsNodup.cons hnot hnod, Vec.cons c0 cs => by
    simp only [List.filter]
    rw [evalAtList_head a as hnot c0 cs]
    have htail_eq :
        as.filter (fun x => decide (evalAtList (a :: as) (Vec.cons c0 cs) x ≠ F3.z0)) =
        as.filter (fun x => decide (evalAtList as cs x ≠ F3.z0)) := by
      apply filter_congr_on_mem
      intro x hx
      rw [evalAtList_tail a as hnot c0 cs x hx]
    rw [htail_eq]
    have ih := support_length_evalAtList hnod cs
    simp only [weight]
    by_cases hc0 : c0 = F3.z0
    · subst hc0
      have hd0 : decide (F3.z0 ≠ F3.z0) = false := rfl
      rw [hd0]
      simp only [↓reduceIte, Nat.zero_add]
      exact ih
    · have hd1 : decide (c0 ≠ F3.z0) = true := decide_eq_true hc0
      rw [hd1]
      simp only [hc0, ↓reduceIte, List.length_cons]
      omega

theorem coeffs_evalAtList {n : Nat} :
    ∀ (pts : List (Vec F3 n)) (c : Vec F3 pts.length) (e : Vec F3 n),
      coeffs n (evalAtList pts c) e =
      dot (vecOfList (fun a => coeffs n (deltaFn a) e) pts) c
  | [], Vec.nil, e => by
    simp only [evalAtList, vecOfList, dot]
    exact coeffs_zero n e
  | a :: as, Vec.cons c0 cs, e => by
    have hfun :
        evalAtList (a :: as) (Vec.cons c0 cs) =
        (fun x => c0 * deltaFn a x + evalAtList as cs x) := rfl
    rw [hfun, coeffs_add, coeffs_smul, coeffs_evalAtList as cs e]
    simp only [vecOfList, dot, F3.mul_comm c0]

/-! ### Bivariate expansion of `monom e (-x - y)` and degree conservation -/

def bicoeff1 : F3 → F3 → F3 → F3
  | F3.z0, F3.z0, F3.z0 => F3.z1
  | F3.z1, F3.z1, F3.z0 => F3.z2
  | F3.z1, F3.z0, F3.z1 => F3.z2
  | F3.z2, F3.z2, F3.z0 => F3.z1
  | F3.z2, F3.z1, F3.z1 => F3.z2
  | F3.z2, F3.z0, F3.z2 => F3.z1
  | _, _, _ => F3.z0

theorem bicoeff1_deg {e a b : F3} (h : bicoeff1 e a b ≠ F3.z0) :
    F3.toDeg a + F3.toDeg b = F3.toDeg e := by
  cases e <;> cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

theorem bicoeff1_expand (e x y : F3) :
    F3.powExp ((-x) + (-y)) e =
    sumF3 [F3.z0, F3.z1, F3.z2] (fun a =>
      sumF3 [F3.z0, F3.z1, F3.z2] (fun b =>
        bicoeff1 e a b * F3.powExp x a * F3.powExp y b)) := by
  cases e <;> cases x <;> cases y <;> rfl

def bicoeff : {n : Nat} → Vec F3 n → Vec F3 n → Vec F3 n → F3
  | 0, Vec.nil, Vec.nil, Vec.nil => F3.z1
  | _ + 1, Vec.cons e es, Vec.cons a as, Vec.cons b bs =>
    bicoeff1 e a b * bicoeff es as bs

theorem bicoeff_deg : ∀ {n : Nat} {e a b : Vec F3 n},
    bicoeff e a b ≠ F3.z0 → deg a + deg b = deg e
  | 0, Vec.nil, Vec.nil, Vec.nil, _ => rfl
  | _ + 1, Vec.cons e es, Vec.cons a as, Vec.cons b bs, h => by
    simp only [bicoeff] at h
    have h1 : bicoeff1 e a b ≠ F3.z0 := fun h0 => h (by rw [h0, F3.zero_mul])
    have h2 : bicoeff es as bs ≠ F3.z0 := fun h0 => h (by rw [h0, F3.mul_zero])
    have hd1 := bicoeff1_deg h1
    have hd2 := bicoeff_deg h2
    simp only [deg]
    omega

theorem sumF3_allVecs_succ {n : Nat} (f : Vec F3 (n + 1) → F3) :
    sumF3 (allVecs (n + 1)) f =
    sumF3 [F3.z0, F3.z1, F3.z2] (fun c => sumF3 (allVecs n) (fun u => f (Vec.cons c u))) := by
  simp only [allVecs, sumF3_append, sumF3_map, sumF3, F3.add_zero]
  cases (sumF3 (allVecs n) (fun u => f (Vec.cons F3.z0 u))) <;>
    cases (sumF3 (allVecs n) (fun u => f (Vec.cons F3.z1 u))) <;>
    cases (sumF3 (allVecs n) (fun u => f (Vec.cons F3.z2 u))) <;> rfl

theorem monom_neg_add_expand : ∀ {n : Nat} (e x y : Vec F3 n),
    monom e (vadd (vneg x) (vneg y)) =
    sumF3 (allVecs n) (fun a =>
      sumF3 (allVecs n) (fun b => bicoeff e a b * monom a x * monom b y))
  | 0, Vec.nil, Vec.nil, Vec.nil => rfl
  | n + 1, Vec.cons e0 es, Vec.cons x0 xs, Vec.cons y0 ys => by
    simp only [vneg, vadd, monom]
    rw [bicoeff1_expand e0 x0 y0, monom_neg_add_expand es xs ys]
    rw [sumF3_allVecs_succ]
    rw [sumF3_mul_right]
    apply sumF3_congr
    intro a0 _
    rw [sumF3_mul_right]
    have hpull :
        sumF3 [F3.z0, F3.z1, F3.z2] (fun b0 =>
          bicoeff1 e0 a0 b0 * F3.powExp x0 a0 * F3.powExp y0 b0 *
            sumF3 (allVecs n) (fun as =>
              sumF3 (allVecs n) (fun bs => bicoeff es as bs * monom as xs * monom bs ys))) =
        sumF3 [F3.z0, F3.z1, F3.z2] (fun b0 =>
          sumF3 (allVecs n) (fun as =>
            (bicoeff1 e0 a0 b0 * F3.powExp x0 a0 * F3.powExp y0 b0) *
              sumF3 (allVecs n) (fun bs => bicoeff es as bs * monom as xs * monom bs ys))) :=
      sumF3_congr _ (fun _ _ => sumF3_mul_left _ _ _)
    rw [hpull, sumF3_comm [F3.z0, F3.z1, F3.z2] (allVecs n)]
    apply sumF3_congr
    intro as _
    rw [sumF3_allVecs_succ]
    apply sumF3_congr
    intro b0 _
    rw [sumF3_mul_left]
    apply sumF3_congr
    intro bs _
    simp only [bicoeff, monom]
    cases (bicoeff1 e0 a0 b0) <;> cases (F3.powExp x0 a0) <;> cases (F3.powExp y0 b0) <;>
      cases (bicoeff es as bs) <;> cases (monom as xs) <;> cases (monom bs ys) <;> rfl

/-! ### Cap Set Definition and Equivalence with 3-Term Arithmetic Progressions -/

/-- Three vectors `x, y, z ∈ F_3^n` form a 3-term arithmetic progression iff `x + z = 2y`. -/
def IsThreeTermAP {n : Nat} (x y z : Vec F3 n) : Prop :=
  vadd x z = vadd y y

theorem isThreeTermAP_iff_sum_zero {n : Nat} (x y z : Vec F3 n) :
    IsThreeTermAP x y z ↔ vadd (vadd x y) z = vzero n := by
  induction x with
  | nil =>
    cases y; cases z
    simp [IsThreeTermAP, vadd, vzero]
  | cons a xs ih =>
    cases y with
    | cons b ys =>
      cases z with
      | cons c zs =>
        simp only [IsThreeTermAP, vadd, vzero]
        have h1d : (a + c = b + b) ↔ ((a + b) + c = F3.z0) := by
          cases a <;> cases b <;> cases c <;> decide
        constructor
        · intro h
          rcases vec_cons_inj h with ⟨hhead, htail⟩
          rw [h1d.mp hhead, (ih ys zs).mp htail]
        · intro h
          rcases vec_cons_inj h with ⟨hhead, htail⟩
          rw [h1d.mpr hhead, (ih ys zs).mpr htail]

/-- A subset `A ⊆ F_3^n` (represented as a duplicate-free list) is a **Cap Set**
    iff every 3-term arithmetic progression `x + y + z = 0` in `A` is trivial (`x = y = z`). -/
def IsCapSet {n : Nat} (A : List (Vec F3 n)) : Prop :=
  IsNodup A ∧ ∀ x, x ∈ A → ∀ y, y ∈ A → ∀ z, z ∈ A →
    vadd (vadd x y) z = vzero n → x = y ∧ y = z

/-- Equivalent formulation: `A` contains no three pairwise-distinct elements in 3-term AP. -/
theorem isCapSet_iff_no_distinct_AP {n : Nat} (A : List (Vec F3 n)) :
    IsCapSet A ↔
      (IsNodup A ∧ ∀ x, x ∈ A → ∀ y, y ∈ A → ∀ z, z ∈ A →
        IsThreeTermAP x y z → ¬(x ≠ y ∧ y ≠ z ∧ x ≠ z)) := by
  constructor
  · rintro ⟨hnod, hcap⟩
    refine ⟨hnod, ?_⟩
    intro x hx y hy z hz hap ⟨hxy, _, _⟩
    have hz0 := (isThreeTermAP_iff_sum_zero x y z).mp hap
    exact hxy (hcap x hx y hy z hz hz0).1
  · rintro ⟨hnod, hno⟩
    refine ⟨hnod, ?_⟩
    intro x hx y hy z hz hz0
    have hap := (isThreeTermAP_iff_sum_zero x y z).mpr hz0
    by_cases hxy : x = y
    · subst hxy
      have hzx : z = x := eq_of_vsum_zero_left hz0
      exact ⟨rfl, hzx.symm⟩
    · by_cases hyz : y = z
      · subst hyz
        have hxy' : x = y := eq_of_vsum_zero_right hz0
        exact ⟨hxy', rfl⟩
      · by_cases hxz : x = z
        · subst hxz
          have hyx : y = x := eq_of_vsum_zero_mid hz0
          exact ⟨hyx.symm, hyx⟩
        · exact False.elim (hno x hx y hy z hz hap ⟨hxy, hyz, hxz⟩)

/-! ### Main Theorem 1: Ellenberg–Gijswijt / Croot–Lev–Pach Exact Polynomial Bound -/

/-- **Theorem 1 (Ellenberg–Gijswijt Polynomial Method Bound, *Annals of Mathematics* 2017)**:
    For every `n : Nat` and every Cap Set `A ⊆ F_3^n`,
      `A.length ≤ 3 * (lowExps n).length`. -/
theorem capset_polynomial_bound {n : Nat} (A : List (Vec F3 n)) (hA : IsCapSet A) :
    A.length ≤ 3 * (lowExps n).length := by
  rcases hA with ⟨hnodA, hcapA⟩
  let d := (2 * n) / 3
  let D := 2 * d + 1
  -- Step 1: Build homogeneous linear system requiring high-degree coefficients (> D) to vanish.
  let eqs : List (Vec F3 A.length) :=
    (highExps n).map (fun e => vecOfList (fun a => coeffs n (deltaFn a) e) A)
  have heqs_len : eqs.length ≤ (lowExps n).length := by
    rw [List.length_map]
    exact highExps_length_le_lowExps n
  obtain ⟨c, hc_ker, hc_wt⟩ := kernel_hamming_bound A.length eqs
  let P : Vec F3 n → F3 := evalAtList A c
  -- Step 2: P vanishes outside A, and its support Σ inside A has size = weight c ≥ |A| - m_n.
  let Sigma : List (Vec F3 n) := A.filter (fun x => decide (P x ≠ F3.z0))
  have hSigma_nod : IsNodup Sigma := isNodup_filter _ hnodA
  have hSigma_len : Sigma.length = weight c := support_length_evalAtList hnodA c
  -- Step 3: P has degree ≤ D, i.e. P(t) = ∑_{e ∈ midExps n} coeffs n P e * monom e t.
  have hP_deg : ∀ t : Vec F3 n,
      P t = sumF3 (midExps n) (fun e => coeffs n P e * monom e t) := by
    intro t
    rw [← eval_coeffs n P t]
    apply sumF3_filter_eq_of_vanish
    intro e _ hmid_false
    have hgt : deg e > D := by
      cases hle : decide (deg e ≤ D) with
      | true => rw [hle] at hmid_false; cases hmid_false
      | false =>
        have hnot : ¬(deg e ≤ D) := of_decide_eq_false hle
        omega
    have he_high : e ∈ highExps n :=
      List.mem_filter.mpr ⟨mem_allVecs e, decide_eq_true hgt⟩
    have hcoeff0 : coeffs n P e = F3.z0 := by
      show coeffs n (evalAtList A c) e = F3.z0
      rw [coeffs_evalAtList]
      exact hc_ker _ (List.mem_map_of_mem he_high)
    rw [hcoeff0, F3.zero_mul]
  -- Step 4: Expand P(-x - y) into rank-1 monomial pairs of length 2 * (lowExps n).length.
  let Gamma (a b : Vec F3 n) : F3 :=
    sumF3 (midExps n) (fun e => coeffs n P e * bicoeff e a b)
  have hGamma_vanish : ∀ a b : Vec F3 n, deg a > d → deg b > d → Gamma a b = F3.z0 := by
    intro a b ha hb
    apply sumF3_eq_zero
    intro e he
    have he_le : deg e ≤ D := of_decide_eq_true (List.mem_filter.mp he).2
    have hbi0 : bicoeff e a b = F3.z0 := by
      if hne : bicoeff e a b = F3.z0 then
        exact hne
      else
        have hdeg := bicoeff_deg hne
        omega
    rw [hbi0, F3.mul_zero]
  let highA : List (Vec F3 n) :=
    (allVecs n).filter (fun a => !decide (deg a ≤ d))
  let terms1 : List ((Vec F3 n → F3) × (Vec F3 n → F3)) :=
    (lowExps n).map (fun a =>
      (fun x => monom a x,
       fun y => sumF3 (allVecs n) (fun b => Gamma a b * monom b y)))
  let terms2 : List ((Vec F3 n → F3) × (Vec F3 n → F3)) :=
    (lowExps n).map (fun b =>
      (fun x => sumF3 highA (fun a => Gamma a b * monom a x),
       fun y => monom b y))
  let terms := terms1 ++ terms2
  have hterms_len : terms.length = 2 * (lowExps n).length := by
    simp only [terms, terms1, terms2, List.length_append, List.length_map]
    omega
  -- Verify that `sumF3 terms (fun uv => uv.1 x * uv.2 y) = P (-x - y)` for all x, y:
  have hP_expand : ∀ x y : Vec F3 n,
      sumF3 terms (fun uv => uv.1 x * uv.2 y) = P (vadd (vneg x) (vneg y)) := by
    intro x y
    rw [hP_deg (vadd (vneg x) (vneg y))]
    -- Rewrite RHS into double sum over allVecs n × allVecs n with Gamma:
    have hrhs :
        sumF3 (midExps n) (fun e => coeffs n P e * monom e (vadd (vneg x) (vneg y))) =
        sumF3 (allVecs n) (fun a =>
          sumF3 (allVecs n) (fun b => Gamma a b * monom a x * monom b y)) := by
      have step1 :
          sumF3 (midExps n) (fun e => coeffs n P e * monom e (vadd (vneg x) (vneg y))) =
          sumF3 (midExps n) (fun e =>
            sumF3 (allVecs n) (fun a =>
              sumF3 (allVecs n) (fun b =>
                coeffs n P e * (bicoeff e a b * monom a x * monom b y)))) := by
        apply sumF3_congr
        intro e _
        rw [monom_neg_add_expand e x y, sumF3_mul_left]
        apply sumF3_congr
        intro a _
        rw [sumF3_mul_left]
      rw [step1, sumF3_comm (midExps n) (allVecs n)]
      apply sumF3_congr
      intro a _
      rw [sumF3_comm (midExps n) (allVecs n)]
      apply sumF3_congr
      intro b _
      show sumF3 (midExps n) (fun e => coeffs n P e * (bicoeff e a b * monom a x * monom b y)) =
        sumF3 (midExps n) (fun e => coeffs n P e * bicoeff e a b) * monom a x * monom b y
      rw [sumF3_mul_right, sumF3_mul_right]
      apply sumF3_congr
      intro e _
      cases (coeffs n P e) <;> cases (bicoeff e a b) <;>
        cases (monom a x) <;> cases (monom b y) <;> rfl
    rw [hrhs]
    -- Split outer sum over `allVecs n` into `lowExps n` and `highA`:
    rw [sumF3_filter_split (allVecs n) (fun a => decide (deg a ≤ d))]
    simp only [terms, sumF3_append]
    -- Match `terms1` with the `lowExps n` part:
    have ht1 :
        sumF3 terms1 (fun uv => uv.1 x * uv.2 y) =
        sumF3 (lowExps n) (fun a =>
          sumF3 (allVecs n) (fun b => Gamma a b * monom a x * monom b y)) := by
      simp only [terms1, sumF3_map]
      apply sumF3_congr
      intro a _
      rw [sumF3_mul_left]
      apply sumF3_congr
      intro b _
      cases (monom a x) <;> cases (Gamma a b) <;> cases (monom b y) <;> rfl
    -- Match `terms2` with the `highA` part:
    have ht2 :
        sumF3 terms2 (fun uv => uv.1 x * uv.2 y) =
        sumF3 highA (fun a =>
          sumF3 (allVecs n) (fun b => Gamma a b * monom a x * monom b y)) := by
      have hfilt :
          sumF3 highA (fun a =>
            sumF3 (allVecs n) (fun b => Gamma a b * monom a x * monom b y)) =
          sumF3 highA (fun a =>
            sumF3 (lowExps n) (fun b => Gamma a b * monom a x * monom b y)) := by
        apply sumF3_congr
        intro a ha
        have ha_not : (!decide (deg a ≤ d)) = true := (List.mem_filter.mp ha).2
        have ha_gt : deg a > d := by
          cases hda : decide (deg a ≤ d) with
          | true => rw [hda] at ha_not; cases ha_not
          | false =>
            have hn : ¬(deg a ≤ d) := of_decide_eq_false hda
            omega
        apply sumF3_filter_eq_of_vanish
        intro b _ hb_false
        have hb_gt : deg b > d := by
          have hn : ¬(deg b ≤ d) := of_decide_eq_false hb_false
          omega
        rw [hGamma_vanish a b ha_gt hb_gt, F3.zero_mul, F3.zero_mul]
      rw [hfilt, sumF3_comm highA (lowExps n)]
      simp only [terms2, sumF3_map]
      apply sumF3_congr
      intro b _
      rw [sumF3_mul_right]
    rw [ht1]
    show sumF3 (lowExps n) _ + sumF3 terms2 _ = sumF3 (lowExps n) _ + sumF3 highA _
    rw [ht2]
  -- Step 5: On Sigma × Sigma, P(-x - y) is diagonal with non-zero diagonal P(x).
  have hdiag : ∀ x, x ∈ Sigma → ∀ y, y ∈ Sigma →
      sumF3 terms (fun uv => uv.1 x * uv.2 y) = (if x = y then P x else F3.z0) := by
    intro x hx y hy
    rw [hP_expand x y]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, vneg_sub_self]
    · simp only [hxy, ↓reduceIte]
      have hxA : x ∈ A := (List.mem_filter.mp hx).1
      have hyA : y ∈ A := (List.mem_filter.mp hy).1
      have hz_notA : vadd (vneg x) (vneg y) ∉ A := by
        intro hzA
        have hsum0 : vadd (vadd x y) (vadd (vneg x) (vneg y)) = vzero n := vadd_neg_third x y
        exact hxy (hcapA x hxA y hyA _ hzA hsum0).1
      exact evalAtList_outside A c _ hz_notA
  have hd_ne : ∀ x, x ∈ Sigma → P x ≠ F3.z0 :=
    fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  -- Step 6: Apply Lemma B (`diagonal_rank_bound`): Sigma.length ≤ 2 * m_n!
  have hrank : Sigma.length ≤ terms.length :=
    diagonal_rank_bound Sigma hSigma_nod P hd_ne terms hdiag
  omega

end FieldsCapSet
