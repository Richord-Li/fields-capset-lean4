/-
  FieldsCapSet/F3Vec.lean
  =======================
  Self-contained foundational algebra over F_3 and F_3^n in pure Lean 4 (Init only).
  Zero external dependencies, zero `sorry`, zero custom axioms.
-/

namespace FieldsCapSet

/-- The finite field F_3 = {0, 1, 2}. -/
inductive F3 : Type where
  | z0 : F3
  | z1 : F3
  | z2 : F3
  deriving DecidableEq, Repr

namespace F3

def add : F3 → F3 → F3
  | z0, b => b
  | a, z0 => a
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z1 => z0
  | z2, z2 => z1

def neg : F3 → F3
  | z0 => z0
  | z1 => z2
  | z2 => z1

def sub (a b : F3) : F3 := add a (neg b)

def mul : F3 → F3 → F3
  | z0, _ => z0
  | _, z0 => z0
  | z1, b => b
  | a, z1 => a
  | z2, z2 => z1

def inv : F3 → F3
  | z0 => z0
  | z1 => z1
  | z2 => z2

instance : Add F3 := ⟨add⟩
instance : Neg F3 := ⟨neg⟩
instance : Sub F3 := ⟨sub⟩
instance : Mul F3 := ⟨mul⟩

theorem add_zero (a : F3) : a + z0 = a := by cases a <;> rfl
theorem zero_add (a : F3) : z0 + a = a := by cases a <;> rfl
theorem add_comm (a b : F3) : a + b = b + a := by cases a <;> cases b <;> rfl
theorem add_assoc (a b c : F3) : (a + b) + c = a + (b + c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem add_neg (a : F3) : a + (-a) = z0 := by cases a <;> rfl
theorem neg_add (a : F3) : (-a) + a = z0 := by cases a <;> rfl
theorem neg_neg (a : F3) : -(-a) = a := by cases a <;> rfl
theorem neg_zero : (-z0 : F3) = z0 := rfl
theorem neg_add_distrib (a b : F3) : -(a + b) = (-a) + (-b) := by
  cases a <;> cases b <;> rfl

theorem mul_zero (a : F3) : a * z0 = z0 := by cases a <;> rfl
theorem zero_mul (a : F3) : z0 * a = z0 := by cases a <;> rfl
theorem mul_one (a : F3) : a * z1 = a := by cases a <;> rfl
theorem one_mul (a : F3) : z1 * a = a := by cases a <;> rfl
theorem mul_comm (a b : F3) : a * b = b * a := by cases a <;> cases b <;> rfl
theorem mul_assoc (a b c : F3) : (a * b) * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem left_distrib (a b c : F3) : a * (b + c) = a * b + a * c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem right_distrib (a b c : F3) : (a + b) * c = a * c + b * c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem mul_neg (a b : F3) : a * (-b) = -(a * b) := by
  cases a <;> cases b <;> rfl
theorem neg_mul (a b : F3) : (-a) * b = -(a * b) := by
  cases a <;> cases b <;> rfl

theorem inv_mul_cancel {a : F3} (h : a ≠ z0) : inv a * a = z1 := by
  cases a with
  | z0 => exact False.elim (h rfl)
  | z1 => rfl
  | z2 => rfl

theorem mul_inv_cancel {a : F3} (h : a ≠ z0) : a * inv a = z1 := by
  cases a with
  | z0 => exact False.elim (h rfl)
  | z1 => rfl
  | z2 => rfl

theorem mul_ne_zero {a b : F3} (ha : a ≠ z0) (hb : b ≠ z0) : a * b ≠ z0 := by
  cases a <;> cases b <;> intro h <;> first | exact ha rfl | exact hb rfl | cases h

theorem char_three (a : F3) : a + a + a = z0 := by cases a <;> rfl
theorem neg_sub_self (a : F3) : (-a) + (-a) = a := by cases a <;> rfl

theorem eq_of_sum_zero_left {a b : F3} (h : a + a + b = z0) : b = a := by
  cases a <;> cases b <;> first | rfl | cases h

theorem eq_of_sum_zero_mid {a b : F3} (h : a + b + a = z0) : b = a := by
  cases a <;> cases b <;> first | rfl | cases h

theorem eq_of_sum_zero_right {a b : F3} (h : b + a + a = z0) : b = a := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Natural degree of an exponent in {0, 1, 2}. -/
def toDeg : F3 → Nat
  | z0 => 0
  | z1 => 1
  | z2 => 2

/-- Dual exponent 2 - e in {0, 1, 2}. -/
def dual : F3 → F3
  | z0 => z2
  | z1 => z1
  | z2 => z0

theorem dual_involutive (e : F3) : dual (dual e) = e := by cases e <;> rfl
theorem toDeg_le_two (e : F3) : toDeg e ≤ 2 := by cases e <;> decide
theorem toDeg_dual_add (e : F3) : toDeg (dual e) + toDeg e = 2 := by cases e <;> rfl

/-- Monomial power x^e over F_3 for exponent e in {0, 1, 2} (with 0^0 = 1). -/
def powExp (x e : F3) : F3 :=
  match e with
  | z0 => z1
  | z1 => x
  | z2 => x * x

end F3

/-! ### Finite sums in F_3 and Nat over Lists -/

def sumF3 {α : Type} (xs : List α) (f : α → F3) : F3 :=
  match xs with
  | [] => F3.z0
  | x :: rest => f x + sumF3 rest f

theorem sumF3_nil {α : Type} (f : α → F3) : sumF3 [] f = F3.z0 := rfl
theorem sumF3_cons {α : Type} (x : α) (xs : List α) (f : α → F3) :
    sumF3 (x :: xs) f = f x + sumF3 xs f := rfl

theorem sumF3_congr {α : Type} (xs : List α) {f g : α → F3}
    (h : ∀ x, x ∈ xs → f x = g x) : sumF3 xs f = sumF3 xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumF3]
    rw [h x (List.Mem.head rest), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem sumF3_zero {α : Type} (xs : List α) : sumF3 xs (fun _ => F3.z0) = F3.z0 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => simp only [sumF3, ih, F3.zero_add]

theorem sumF3_eq_zero {α : Type} (xs : List α) {f : α → F3}
    (h : ∀ x, x ∈ xs → f x = F3.z0) : sumF3 xs f = F3.z0 := by
  rw [sumF3_congr xs (g := fun _ => F3.z0) h, sumF3_zero]

theorem sumF3_add {α : Type} (xs : List α) (f g : α → F3) :
    sumF3 xs (fun x => f x + g x) = sumF3 xs f + sumF3 xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumF3, ih]
    cases (f x) <;> cases (g x) <;> cases (sumF3 rest f) <;> cases (sumF3 rest g) <;> rfl

theorem sumF3_mul_left {α : Type} (c : F3) (xs : List α) (f : α → F3) :
    c * sumF3 xs f = sumF3 xs (fun x => c * f x) := by
  induction xs with
  | nil => exact F3.mul_zero c
  | cons x rest ih =>
    simp only [sumF3, F3.left_distrib, ih]

theorem sumF3_mul_right {α : Type} (c : F3) (xs : List α) (f : α → F3) :
    sumF3 xs f * c = sumF3 xs (fun x => f x * c) := by
  induction xs with
  | nil => exact F3.zero_mul c
  | cons x rest ih =>
    simp only [sumF3, F3.right_distrib, ih]

theorem sumF3_append {α : Type} (xs ys : List α) (f : α → F3) :
    sumF3 (xs ++ ys) f = sumF3 xs f + sumF3 ys f := by
  induction xs with
  | nil => simp [sumF3, F3.zero_add]
  | cons x rest ih =>
    simp only [List.cons_append, sumF3, ih, F3.add_assoc]

theorem sumF3_map {α β : Type} (xs : List α) (g : α → β) (f : β → F3) :
    sumF3 (xs.map g) f = sumF3 xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, sumF3, ih]

theorem sumF3_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → F3) :
    sumF3 xs (fun x => sumF3 ys (fun y => f x y)) =
    sumF3 ys (fun y => sumF3 xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    exact (sumF3_eq_zero ys (fun _ _ => rfl)).symm
  | cons x rest ih =>
    simp only [sumF3, ih, ← sumF3_add]

theorem sumF3_filter_split {α : Type} (xs : List α) (p : α → Bool) (f : α → F3) :
    sumF3 xs f = sumF3 (xs.filter p) f + sumF3 (xs.filter (fun x => !p x)) f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumF3, List.filter]
    cases hp : p x with
    | true =>
      simp only [Bool.not_true, sumF3]
      rw [ih, F3.add_assoc]
    | false =>
      simp only [Bool.not_false, sumF3]
      rw [ih]
      cases (f x) <;> cases (sumF3 (List.filter p rest) f) <;>
        cases (sumF3 (List.filter (fun y => !p y) rest) f) <;> rfl

theorem sumF3_filter_eq_of_vanish {α : Type} (xs : List α) (p : α → Bool) (f : α → F3)
    (h : ∀ x, x ∈ xs → p x = false → f x = F3.z0) :
    sumF3 xs f = sumF3 (xs.filter p) f := by
  rw [sumF3_filter_split xs p f]
  have hz : sumF3 (xs.filter (fun x => !p x)) f = F3.z0 := by
    apply sumF3_eq_zero
    intro x hx
    have hmem := (List.mem_filter.mp hx).1
    have hp : (!p x) = true := (List.mem_filter.mp hx).2
    cases hpx : p x with
    | false => exact h x hmem hpx
    | true => rw [hpx] at hp; cases hp
  rw [hz, F3.add_zero]

/-! ### Natural-number sums over Lists -/

def sumNat {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + sumNat rest f

theorem sumNat_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumNat (xs ++ ys) f = sumNat xs f + sumNat ys f := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    sumNat (xs.map g) f = sumNat xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [sumNat, ih]

theorem sumNat_mul_left {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    c * sumNat xs f = sumNat xs (fun x => c * f x) := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih => simp [sumNat, Nat.left_distrib, ih]

theorem sumNat_filter_le {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    sumNat (xs.filter p) f ≤ sumNat xs f := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    simp only [List.filter, sumNat]
    cases p x with
    | true =>
      simp only [sumNat]
      exact Nat.add_le_add_left ih (f x)
    | false =>
      exact Nat.le_trans ih (Nat.le_add_left (sumNat rest f) (f x))

theorem sumNat_const_le {α : Type} (xs : List α) (B : Nat) (f : α → Nat)
    (h : ∀ x, x ∈ xs → B ≤ f x) : xs.length * B ≤ sumNat xs f := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih =>
    simp only [List.length_cons, sumNat, Nat.right_distrib, Nat.one_mul]
    rw [Nat.add_comm (rest.length * B) B]
    exact Nat.add_le_add (h x (List.Mem.head rest)) (ih (fun y hy => h y (List.Mem.tail x hy)))

/-! ### Length-indexed vectors Vec α n and F_3^n -/

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)
  deriving DecidableEq, Repr

def vzero : (n : Nat) → Vec F3 n
  | 0 => Vec.nil
  | n + 1 => Vec.cons F3.z0 (vzero n)

def vones : (n : Nat) → Vec F3 n
  | 0 => Vec.nil
  | n + 1 => Vec.cons F3.z1 (vones n)

def vadd : {n : Nat} → Vec F3 n → Vec F3 n → Vec F3 n
  | 0, Vec.nil, Vec.nil => Vec.nil
  | _ + 1, Vec.cons a u, Vec.cons b v => Vec.cons (a + b) (vadd u v)

def vneg : {n : Nat} → Vec F3 n → Vec F3 n
  | 0, Vec.nil => Vec.nil
  | _ + 1, Vec.cons a u => Vec.cons (-a) (vneg u)

def vsmul : {n : Nat} → F3 → Vec F3 n → Vec F3 n
  | 0, _, Vec.nil => Vec.nil
  | _ + 1, c, Vec.cons a u => Vec.cons (c * a) (vsmul c u)

def vappend : {k m : Nat} → Vec F3 k → Vec F3 m → Vec F3 (k + m)
  | 0, m, Vec.nil, w => by rw [Nat.zero_add]; exact w
  | k + 1, m, Vec.cons a u, w => by
    rw [Nat.succ_add]
    exact Vec.cons a (vappend u w)

theorem vadd_zero {n : Nat} (u : Vec F3 n) : vadd u (vzero n) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [vzero, vadd, F3.add_zero, ih]

theorem zero_vadd {n : Nat} (u : Vec F3 n) : vadd (vzero n) u = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [vzero, vadd, F3.zero_add, ih]

theorem vadd_comm {n : Nat} (u v : Vec F3 n) : vadd u v = vadd v u := by
  induction u with
  | nil => cases v; rfl
  | cons a u ih =>
    cases v with
    | cons b v => simp [vadd, F3.add_comm, ih]

theorem vadd_assoc {n : Nat} (u v w : Vec F3 n) :
    vadd (vadd u v) w = vadd u (vadd v w) := by
  induction u with
  | nil => cases v; cases w; rfl
  | cons a u ih =>
    cases v with
    | cons b v =>
      cases w with
      | cons c w => simp [vadd, F3.add_assoc, ih]

theorem vneg_sub_self {n : Nat} (u : Vec F3 n) : vadd (vneg u) (vneg u) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [vneg, vadd, F3.neg_sub_self, ih]

theorem vadd_self_three {n : Nat} (u : Vec F3 n) : vadd (vadd u u) u = vzero n := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [vadd, vzero, F3.char_three, ih]

theorem vadd_neg_third {n : Nat} (u v : Vec F3 n) :
    vadd (vadd u v) (vadd (vneg u) (vneg v)) = vzero n := by
  induction u with
  | nil => cases v; rfl
  | cons a u ih =>
    cases v with
    | cons b v =>
      simp only [vneg, vadd, vzero]
      have h1 : (a + b) + ((-a) + (-b)) = F3.z0 := by
        cases a <;> cases b <;> rfl
      rw [h1, ih]

def vhead : {n : Nat} → Vec F3 (n + 1) → F3
  | _, Vec.cons a _ => a

def vtail : {n : Nat} → Vec F3 (n + 1) → Vec F3 n
  | _, Vec.cons _ u => u

theorem vec_cons_inj {n : Nat} {a b : F3} {u v : Vec F3 n}
    (h : Vec.cons a u = Vec.cons b v) : a = b ∧ u = v :=
  ⟨congrArg vhead h, congrArg vtail h⟩

theorem eq_of_vsum_zero_left {n : Nat} {u v : Vec F3 n}
    (h : vadd (vadd u u) v = vzero n) : v = u := by
  induction u with
  | nil => cases v; rfl
  | cons a u ih =>
    cases v with
    | cons b v =>
      simp only [vadd, vzero] at h
      rcases vec_cons_inj h with ⟨hab, huv⟩
      rw [F3.eq_of_sum_zero_left hab, ih huv]

theorem eq_of_vsum_zero_mid {n : Nat} {u v : Vec F3 n}
    (h : vadd (vadd u v) u = vzero n) : v = u := by
  rw [vadd_assoc, vadd_comm v u, ← vadd_assoc] at h
  exact eq_of_vsum_zero_left h

theorem eq_of_vsum_zero_right {n : Nat} {u v : Vec F3 n}
    (h : vadd (vadd v u) u = vzero n) : v = u := by
  rw [vadd_comm v u] at h
  exact eq_of_vsum_zero_mid h

/-! ### Complete enumeration of F_3^n -/

def allVecs : (n : Nat) → List (Vec F3 n)
  | 0 => [Vec.nil]
  | n + 1 =>
    (allVecs n).map (Vec.cons F3.z0) ++
    (allVecs n).map (Vec.cons F3.z1) ++
    (allVecs n).map (Vec.cons F3.z2)

theorem allVecs_length (n : Nat) : (allVecs n).length = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allVecs, List.length_append, List.length_map, ih]
    omega

theorem mem_allVecs {n : Nat} (v : Vec F3 n) : v ∈ allVecs n := by
  induction v with
  | nil => exact List.Mem.head []
  | cons a u ih =>
    simp only [allVecs]
    cases a with
    | z0 =>
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_map_of_mem ih
    | z1 =>
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map_of_mem ih
    | z2 =>
      apply List.mem_append_right
      exact List.mem_map_of_mem ih

end FieldsCapSet
