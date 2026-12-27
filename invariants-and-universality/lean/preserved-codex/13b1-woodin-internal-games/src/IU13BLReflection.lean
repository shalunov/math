import IU13BLStageCode

/-! Stationary reflection at omega-two. Parameters are selected in M,
not by external choice over the intermediate structures. Each local
hypothesis concerns just one sign of the relation on its old reals. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
  {F d k r x y a b n s t p q z u v i j W : M.obj}
open IU16410.ZFCModel.Columns13B1 IU13B1.Reflection
variable {B A S α h P : M.obj}

def LocalDefinitions (M : ZFCModel.{0}) (B S h k A : M.obj) :=
  ∀ α, M.mem α S → ∃ G : ZFCModel.{0}, ∃ i : Inclusion G M,
    ∃ h₀ k₀ A₀, Pairing G h₀ ∧ Numbering G k₀ ∧ i.j h₀ = h ∧ i.j k₀ = k ∧
      RowsAt i B α ∧
      (∀ x y, real G x → real G y → (M.atPair A (i.j x) (i.j y) ↔ G.atPair A₀ x y)) ∧
      SigmaTwo G A₀

theorem reflect_code (bank : Bank13B2.output M M.omegaTwo M.omegaOne M.omega B)
    (cover : ∀ u, real M u → ∃ α, M.mem α M.omegaTwo ∧ Occurs M B α u)
    (s : Stationary M S) (d : LocalDefinitions M B S h k A) :
    Numbering M k ∧ ∃ r, real M r ∧ Defines M A (Hit M M.omega k r) := by
  obtain ⟨α,m,_⟩ := s.2 _ (whole M)
  obtain ⟨G,i,h₀,k₀,_,p,n,eh,ek,_⟩ := d α m
  have q := pairing_image i p
  have N := numbering_image i n
  rw [eh] at q
  rw [ek] at N
  refine ⟨N,freeze_parameter bank cover s q ?_⟩
  intro β t
  obtain ⟨G',j,u,v,R,ph,n',eu,ev,rows,l,o⟩ := d β t
  rw [←eu,←ev]
  exact stage_code j n' ph rows l o

theorem reflect_sigma (bank : Bank13B2.output M M.omegaTwo M.omegaOne M.omega B)
    (cover : ∀ u, real M u → ∃ α, M.mem α M.omegaTwo ∧ Occurs M B α u)
    (s : Stationary M S) (d : LocalDefinitions M B S h k A) : SigmaTwo M A := by
  obtain ⟨N,q⟩ := reflect_code bank cover s d
  obtain ⟨_,p⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  exact (sigma_codes N p).mpr q

end IU13B.ModelBT.Wadge.Projective
