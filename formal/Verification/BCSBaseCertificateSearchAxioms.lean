import Papers.LowTotalDegree.BCSHalting.BaseCertificateSearch

open Papers.LowTotalDegree.BCSHalting.BaseNormalClosureCertificate

#print axioms findCertificate
#print axioms findCertificate_spec
#print axioms Deductions.searchCertificates

def sampleRelator (_ : Unit) : FreeGroup Unit := FreeGroup.of () * FreeGroup.of ()

theorem sampleInClosure : sampleRelator () ∈ Subgroup.normalClosure (Set.range sampleRelator) :=
  Subgroup.subset_normalClosure (Set.mem_range_self ())

/-- info: 1 -/
#guard_msgs in
#eval (findCertificate sampleRelator (sampleRelator ()) sampleInClosure).length
