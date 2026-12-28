import RiseOriginalHeight
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

/-- A single numbering of the finite rounded tables works across subsequent extensions. -/
def Numbering (V : ZFCModel.{0}) (B f : V.obj) :=
  Bank V B ∧ V.Map f B V.omega ∧ V.InjOn f B

theorem numbering (V : ZFCModel.{0}) : ∃ B f, Numbering V B f := by
  obtain ⟨W⟩ := stock_exists V
  obtain ⟨B,d,_,f,m,i⟩ := rounded_bank W
  exact ⟨_,_,d,m,i⟩

theorem Numbering.up (h : Numbering V B f) (e : Inclusion V E) :
    Numbering E (e.j B) (e.j f) := by
  have m := lift_map e h.2.1
  rw [e.natural] at m
  refine ⟨?_,m,lift_inj e h.2.1 h.2.2⟩
  intro z
  refine ⟨?_,old_tag e h.1⟩
  intro b
  obtain ⟨u,t,rfl⟩ := (e.members _ _).mp b
  obtain ⟨i,k,x,y,rfl,a,b,c,d⟩ := (h.1 _).mp t
  unfold tag
  simp only [e.ordered]
  exact ⟨_,_,_,_,rfl,(digit e _).mpr ⟨_,a,rfl⟩,(digit e _).mpr ⟨_,b,rfl⟩,
    (transferSub e _ _).mpr c,(transferSub e _ _).mpr d⟩

theorem Numbering.stem (h : Numbering V B f) (a : PairOK W s H) : V.sub s B := by
  obtain ⟨T,t⟩ := valid_stems_exist W
  exact (valid_sub t h.1 ((t _).mpr ⟨a.1,a.2.2⟩)).1

def Captures (V : ZFCModel.{0}) (f r t : V.obj) :=
  ∀ z, V.mem z r ↔ ∃ n, V.atPair f z n ∧ V.mem n t

theorem Numbering.record (h : Numbering V B f) (u : V.sub r B) :
    ∃ t, V.mem t (C V) ∧ Captures V f r t := by
  obtain ⟨t,b⟩ := V.cut V.omega (push r (V.env f))
    (fun a => ∃ z, V.mem z (a 1) ∧ V.atPair (a 2) z (a 0)) (by int16410)
  change ∀ n, V.mem n t ↔ V.mem n V.omega ∧ ∃ z, V.mem z r ∧ V.atPair f z n at b
  refine ⟨_,(V.laws.power_spec _ _).mpr (fun _ m => ((b _).mp m).1),?_⟩
  intro z
  constructor
  · intro m
    have w := h.2.1.2 _ (u _ m)
    exact ⟨_,w.2,(b _).mpr ⟨w.1,z,m,w.2⟩⟩
  rintro ⟨n,l,o⟩
  obtain ⟨_,w,k,a⟩ := (b _).mp o
  obtain ⟨x,p,e⟩ := h.2.1.1 _ l
  have i := (ordered_inj (M := V) e).1
  subst x
  exact (h.2.2 _ _ (u _ k) p ((map_at h.2.1 a).trans (map_at h.2.1 l).symm)) ▸ k

end IU13B2.Dyadic.InternalTree.Loom
