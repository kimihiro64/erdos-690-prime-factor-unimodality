module

public import PrimeFactorUnimodality.Helpers.FiniteCertificates.Generated.Row23.Part01

@[expose] public section

/-! Facade for the generated bounded selection row at endpoint 23. -/

namespace PrimeFactorUnimodality

set_option linter.style.longLine false in
theorem numericalRow23 :
    selectionRowBounded 4 primePrefix23 =
      [1658880, 3679488, 2949120, 1141616, 239904] :=
  numericalRow23_23

end PrimeFactorUnimodality
