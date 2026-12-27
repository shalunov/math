import StreamPoints1796

/-! Restriction through two named rational completions. The missing group
can be a proper additive subgroup. No vector space structure is required
on its carrier. The three maps start with separate names. -/
noncomputable section
namespace IU1796.Groups
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost Points
universe u v
attribute [local instance] realSpace restricted codedSpace
variable {M : Hull.{u}} {G : Generic M C.{u}} {A D : WTests.{u}} {a : Local M A} {d : Local M D}

def ViaSpaces (F : Subfield ℝ) (s : Base G a) (t : Base G d) : Prop :=
  letI := s.basis.topology
  letI := t.basis.topology
  ∃ (X Y : Type v) (_ : NormedAddCommGroup X) (_ : NormedSpace ℚ X)
    (_ : NormedAddCommGroup Y) (_ : NormedSpace ℚ Y)
    (P : IU1796.Presentation G Label.{u} X) (Q : IU1796.Presentation G Label.{u} Y)
    (S : Submodule F (Completion X)) (T : Submodule F (Completion Y))
    (i : Points G a →* Multiplicative S) (j : Multiplicative T →* Points G d)
    (V : Submodule F T) (e : S ≃L[F] V) (I E J : W.{u}),
    Completes P S ∧ Completes Q T ∧ IsEmbedding i ∧ IsEmbedding j ∧
    Own M I ∧ Own M E ∧ Own M J ∧
    (∀ x, ∀ z, Own M z → (In G (pair x.raw z) I ↔ StreamPoint P (i x).toAdd.val z)) ∧
    (∀ x : S, ∀ z, Own M z → StreamPoint P x.val z → ∀ w, Own M w →
      (In G (pair z w) E ↔ StreamPoint Q (e x).val.val w)) ∧
    (∀ y : T, ∀ w, Own M w → StreamPoint Q y.val w → ∀ r : Points G d,
      In G (pair w r.raw) J ↔ j (Multiplicative.ofAdd y) = r)

theorem restrict_streams :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ F : Subfield ℝ, ∀ A D : WTests.{u},
      ∀ (a : Local M A) (d : Local M D) (s : Base G a) (t : Base G d),
      ViaSpaces.{u,v} F s t → Named s t := by
  filter_upwards [stream_extent.{u,v},composition (B := C.{u})] with M st comp G F A D a d s t e
  let _ := s.basis.topology
  let _ := t.basis.topology
  obtain ⟨X,Y,_,_,_,_,P,Q,S,T,i,j,V,f,I,E,J,hs,ht,hi,hj,hI,hE,hJ,ri,re,rj⟩ := e
  obtain ⟨R,hR,r⟩ := comp G rows (st G).1 D.carrier d.car E hE J hJ
  obtain ⟨L,hL,l⟩ := comp G A.carrier a.car D.carrier d.car I hI R hR
  let g : S →+ T := V.subtype.toAddMonoidHom.comp f.toLinearEquiv.toLinearMap.toAddMonoidHom
  let m : Multiplicative S →* Multiplicative T := AddMonoidHom.toMultiplicative g
  have h : IsEmbedding m := by
    have k : IsEmbedding (Subtype.val : V → T) := IsEmbedding.subtypeVal
    exact k.comp f.toHomeomorph.isEmbedding
  refine ⟨j.comp (m.comp i),hj.comp (h.comp hi),L,hL,fun x y => ?_⟩
  rw [l _ x.owned x.full _ y.owned y.full]
  constructor
  · rintro ⟨z,hz,p,q⟩
    have u := (ri x z hz).mp p
    obtain ⟨w,hw,b,c⟩ := (r _ hz (stream_mem u) _ y.owned y.full).mp q
    exact (rj _ w hw ((re (i x).toAdd z hz u w hw).mp b) y).mp c
  · intro eq
    obtain ⟨z,hz,p⟩ := ((st G).2 X P).2 F S hs (i x).toAdd
    obtain ⟨w,hw,q⟩ := ((st G).2 Y Q).2 F T ht (f (i x).toAdd).val
    exact ⟨z,hz,(ri x z hz).mpr p,(r _ hz (stream_mem p) _ y.owned y.full).mpr
      ⟨w,hw,(re (i x).toAdd z hz p w hw).mpr q,(rj _ w hw q y).mpr eq⟩⟩

def StreamExclusion (G : Generic M C.{u}) (F : Subfield ℝ) (p : F) : Prop :=
  ∀ j : Places.{u}, Has M j → ∀ L : W.{u}, Own M L →
    ∃ A, Own M A ∧ Presents p.val A ∧ Interpreted G A ∧
      ∀ i : j.toOrd.val.ToType, Has M i → ∀ D, Own M D → Same G (Raw.read L i) (pack D) →
        ∀ (a : Local M A) (d : Local M D) (s : Base G a) (t : Base G d), ¬ViaSpaces.{u,v} F s t

theorem stream_exclusion (h : GCH.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ F : Subfield ℝ, ∀ p : F, 2 < p →
      StreamExclusion.{u,v} G F p := by
  filter_upwards [additive_low h,restrict_streams.{u,v}] with M lo r G F p hp j hj L hl
  obtain ⟨A,ha,pa,g,k⟩ := lo G p.val ((two_coe F).symm.trans_lt hp) j hj L hl
  exact ⟨A,ha,pa,g,fun i hi D hd e a d s t z => k _ hi _ hd e ⟨a,s,d,t,r G F A D a d s t z⟩⟩

end IU1796.Groups
