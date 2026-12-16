module

public import Challenge
public import Solution

@[expose] public section

/- Each assignment checks the actual proof against the standalone proposition. -/
namespace Audit

/- Declaration-by-declaration definitional equality, checked by reflexivity. -/
example : @Challenge.Edge = @DLP.Edge := rfl
example : @Challenge.E = @DLP.E := rfl
example : @Challenge.cut = @DLP.cut := rfl
example : @Challenge.poly = @DLP.poly := rfl
example : @Challenge.half = @DLP.half := rfl
example : @Challenge.rad = @DLP.rad := rfl
example : @Challenge.entry = @DLP.entry := rfl
example : @Challenge.Triangle = @DLP.Triangle := rfl
example : @Challenge.Supports = @DLP.Supports := rfl
example : @Challenge.face = @DLP.face := rfl
example : @Challenge.Facet = @DLP.Facet := rfl
example : @Challenge.offset = @DLP.offset := rfl

theorem signed_weight_cut : Challenge.signed_weight_cut := @DLP.signed_weight_cut
theorem inradius : Challenge.inradius := @DLP.inradius
theorem support_distance : Challenge.support_distance := @DLP.support_distance
theorem touching_facets : Challenge.touching_facets := @DLP.touching_facets
theorem triangle_inequalities : Challenge.triangle_inequalities := @DLP.triangle_inequalities
theorem metric_facets : Challenge.metric_facets := @DLP.metric_facets
end Audit

#print axioms DLP.small_case
#print axioms DLP.tri_case
#print axioms DLP.merge_bound
#print axioms DLP.row_strict
#print axioms DLP.lower_bound
#print axioms DLP.entry_triangle
#print axioms DLP.optimal_cut
#print axioms DLP.inball
#print axioms DLP.center_unique
#print axioms DLP.contact_facet

#check @DLP.signed_weight_cut
#print axioms DLP.signed_weight_cut
#print axioms Audit.signed_weight_cut
#check @DLP.inradius
#print axioms DLP.inradius
#print axioms Audit.inradius
#check @DLP.support_distance
#print axioms DLP.support_distance
#print axioms Audit.support_distance
#check @DLP.touching_facets
#print axioms DLP.touching_facets
#print axioms Audit.touching_facets
#check @DLP.triangle_inequalities
#print axioms DLP.triangle_inequalities
#print axioms Audit.triangle_inequalities
#check @DLP.metric_facets
#print axioms DLP.metric_facets
#print axioms Audit.metric_facets
