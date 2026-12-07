/-
  FieldsCapSet/Audit.lean
  =======================
  Kernel-level formal verification audit (`#check` and `#print axioms`) for all main theorems.
  Verifies:
    - Zero `sorryAx`
    - Zero compiler-trust axioms (`Lean.ofReduceBool` / `Lean.trustCompiler`)
    - Zero user-declared `axiom`s
-/
import FieldsCapSet

#check @FieldsCapSet.capset_polynomial_bound
#print axioms FieldsCapSet.capset_polynomial_bound

#check @FieldsCapSet.capset_bound_12digits
#print axioms FieldsCapSet.capset_bound_12digits

#check @FieldsCapSet.capset_bound_2755105
#print axioms FieldsCapSet.capset_bound_2755105

#check @FieldsCapSet.finite_field_roth_theorem
#print axioms FieldsCapSet.finite_field_roth_theorem

#check @FieldsCapSet.capset_dim1_max
#print axioms FieldsCapSet.capset_dim1_max

#check @FieldsCapSet.capset_dim2_max
#print axioms FieldsCapSet.capset_dim2_max

#check @FieldsCapSet.cap3_opt_isCapSet
#print axioms FieldsCapSet.cap3_opt_isCapSet

#check @FieldsCapSet.capset_dim3_max
#print axioms FieldsCapSet.capset_dim3_max

#check @FieldsCapSet.cap4_20_isCapSet
#print axioms FieldsCapSet.cap4_20_isCapSet

#check @FieldsCapSet.cap6_112_isCapSet
#print axioms FieldsCapSet.cap6_112_isCapSet

#check @FieldsCapSet.cap112Power_isCapSet
#print axioms FieldsCapSet.cap112Power_isCapSet

#check @FieldsCapSet.capset_bidirectional_sandwich
#print axioms FieldsCapSet.capset_bidirectional_sandwich
