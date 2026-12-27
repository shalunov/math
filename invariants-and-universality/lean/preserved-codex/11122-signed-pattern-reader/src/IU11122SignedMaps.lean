import IU11122StrictNegative

set_option maxHeartbeats 10000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {S I Lc J W : V.obj}

/-- All signed cuts form a set by separation in V. -/
theorem signed_space (hi : Interval V.toSets I) :
    ∃ S, ∀ x, V.mem x S ↔ SignedCut V x := by
  obtain ⟨T,hT⟩ := signed_pool V
  obtain ⟨S,hS⟩ := V.cut (V.power T) (V.env I)
    (fun z => ∃ y, V.mem y (z 1) ∧ Psi V y (z 0))
    (by apply D.some; exact (D.atom V 0 2).both (dPsi V 0 1))
  refine ⟨S,fun x => (hS x).trans ⟨fun ⟨_,_,m,ps⟩ => psi_signed
    (normalized_interval hi m) ps,fun cx => ?_⟩⟩
  obtain ⟨y,ph⟩ := make_phi V x
  exact ⟨(V.laws.power_spec _ _).mpr (fun s m => (hT _).mpr (cx.2.2.1 s m).1),
    y,interval_normalized hi (phi_normalized cx ph),psi_phi cx ph⟩

/-- Two literal maps in the given model. The interval can be exactly
the codomain of the finite-table decoder. -/
structure SignedMaps (V : ZFCModel.{0}) (S I f g : V.obj) : Prop where
  signed : ∀ x, V.mem x S ↔ SignedCut V x
  interval : Interval V.toSets I
  forward : V.Map f S I
  inverse : V.Map g I S
  normalize : ∀ x, V.mem x S → Phi V x (V.app f x)
  unscale : ∀ y, V.mem y I → Psi V y (V.app g y)

theorem signed_maps (hi : Interval V.toSets I) : ∃ S f g, SignedMaps V S I f g := by
  obtain ⟨S,hS⟩ := signed_space hi
  obtain ⟨R,hR⟩ := V.relate S I (V.env I) (fun z => Phi V (z 0) (z 1)) (dPhi V 0 1)
  obtain ⟨T,hT⟩ := V.relate I S (V.env I) (fun z => Psi V (z 0) (z 1)) (dPsi V 0 1)
  obtain ⟨f,mf,hf⟩ := select hR (by
    intro x m
    obtain ⟨y,ph⟩ := make_phi V x
    exact ⟨y,interval_normalized hi (phi_normalized ((hS _).mp m) ph),ph⟩)
  obtain ⟨g,mg,hg⟩ := select hT (by
    intro y m
    obtain ⟨x,ps⟩ := make_psi V y
    exact ⟨x,(hS x).mpr (psi_signed (normalized_interval hi m) ps),ps⟩)
  exact ⟨S,f,g,hS,hi,mf,mg,hf,hg⟩

theorem SignedMaps.left (iso : SignedMaps V S I f g) (cx : SignedCut V x) :
    V.app g (V.app f x) = x := by
  have m := (iso.signed _).mpr cx
  exact psi_unique (iso.unscale _ (iso.forward.2 x m).1) (psi_phi cx (iso.normalize _ m))

theorem SignedMaps.right (iso : SignedMaps V S I f g) (cy : Normalized V y) :
    V.app f (V.app g y) = y := by
  have m := interval_normalized iso.interval cy
  exact phi_unique (iso.normalize _ (iso.inverse.2 y m).1) (phi_psi cy (iso.unscale _ m))

theorem SignedMaps.increasing (iso : SignedMaps V S I f g)
    (cx : SignedCut V x) (cy : SignedCut V y) :
    LT V.toSets x y ↔ LT V.toSets (V.app f x) (V.app f y) :=
  phi_lt cx cy (iso.normalize _ ((iso.signed _).mpr cx))
    (iso.normalize _ ((iso.signed _).mpr cy))

theorem SignedMaps.inverse_increasing (iso : SignedMaps V S I f g)
    (cx : Normalized V x) (cy : Normalized V y) :
    LT V.toSets (V.app g x) (V.app g y) ↔ LT V.toSets x y := by
  have l := iso.unscale _ (interval_normalized iso.interval cx)
  have r := iso.unscale _ (interval_normalized iso.interval cy)
  exact phi_lt (psi_signed cx l) (psi_signed cy r) (phi_psi cx l) (phi_psi cy r)

theorem SignedMaps.middle (iso : SignedMaps V S I f g)
    (hw : Weight (1 : N V) (1+1) a) :
    SignedCut V (V.app g a) ∧ ZeroCut V (V.app g a) ∧ V.app f (V.app g a) = a := by
  obtain ⟨K,t,hK,mt,ht⟩ := make_interval V
  have norm := normalized_interval hK mt
  rw [← weight_unique hw ht] at norm
  have ps := iso.unscale _ (interval_normalized iso.interval norm)
  exact ⟨psi_signed norm ps,half_zero hw ps,iso.right norm⟩

theorem signed_fallback (dc : Decoder V b J I a Lc) (iso : SignedMaps V S I f g)
    (m : V.mem W J) (no : ¬ ∃ y, Normalized V y ∧ CutLimit V W y) :
    V.app Lc W = a ∧ V.app g (V.app Lc W) = V.app g a ∧
    SignedCut V (V.app g (V.app Lc W)) ∧ ZeroCut V (V.app g (V.app Lc W)) := by
  rw [dc.fallback _ m no]
  exact ⟨rfl,rfl,(iso.middle dc.half).1,(iso.middle dc.half).2.1⟩

end
end IU11122
