import GaussianZ.Coding.RademacherPositiveRate
import GaussianZ.OperationalGeometry

/-! The concrete positive-rate base point as a member of the actual
operational region. Full Gaussian-support points are not inferred. -/

namespace GaussianZ.PositiveRateBase

open GaussianZ.OperationalGeometry

theorem gaussianZRademacherRate_mem_operationalRegion
    (p : GaussianZ.Region.Params) :
    gaussianZRademacherRate (toFiniteParams p) ∈ OperationalRegion p := by
  exact ⟨gaussianZRademacherSequence (toFiniteParams p)⟩

end GaussianZ.PositiveRateBase

#print axioms GaussianZ.PositiveRateBase.gaussianZRademacherRate_mem_operationalRegion
