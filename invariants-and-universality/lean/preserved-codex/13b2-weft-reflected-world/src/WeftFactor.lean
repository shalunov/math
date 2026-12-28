import WeftProbeExact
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

theorem record_series {W : Stock V} {m : V.Map p (C V) (C V)}
    (z : Generic (second W p m) G) {r B f : E.obj} (w : FromStems e G r)
    (h : Numbering E B f) : ∃ t, E.mem t (C E) ∧ Captures E f r t := by
  apply h.record
  intro u t
  obtain ⟨s,H,b,d⟩ := (w _).mp t
  obtain ⟨A⟩ := stock_exists E
  exact h.stem (pair_up e A ((stock_pair W _ _).mp (z.valid _ b))) _ d

theorem one_entry (z : Generic (tripleOrder W) G)
    (i : Inclusion (Ext (factor_first z)) E) (k : ∀ u, i.j (ck (factor_first z) u) = e.j u)
    {r g S B f t : E.obj} (w : FromStems i (secondFilter z) r)
    (d : RealizedSeries E (i.j (Dyadic.F (factor_first z))) r g S)
    (h : Numbering E B f) (a : Captures E f r t)
    (v : Triple W (V.ordered p (V.ordered s H))) :
    Event E (Probe E E.omega (C E) f (e.j p) (e.j s) (e.j H)) ∧
    (V.ordered p (V.ordered s H) ∈ G ↔ Probe E E.omega (C E) f (e.j p) (e.j s) (e.j H) t) := by
  obtain ⟨l,u,b⟩ := (triple_iff _ _ _ _).mp v
  obtain ⟨X,c,u₀,m⟩ := projected l e
  obtain ⟨A⟩ := stock_exists E
  refine ⟨probe_event c m _ _ _, (triple_test z i k w d v).trans (exact_probe h
    (h.stem (pair_up e A u)) m u₀ ?_ a d ?_).symm⟩
  · intro x j
    obtain ⟨_,y,rfl⟩ := (e.members _ _).mp j
    obtain ⟨_,g₀⟩ := b _ y
    obtain ⟨_,o,d₀⟩ := m.1 _ ((e.graph _ _ _).mpr g₀)
    exact (ordered_inj (M := E) d₀).1.symm ▸ o
  intro sub
  have j := (first_test (factor_first z) i k d l).mpr sub
  rw [←k]
  exact (transferSub i _ _).mpr ((Dyadic.recover (factor_first z) l).mp j)

def Lookup (V : ZFCModel.{0}) (o c f z t : V.obj) :=
  ∃ p a s H, z = V.ordered p a ∧ a = V.ordered s H ∧ Probe V o c f p s H t

theorem lookup_def (V : ZFCModel.{0}) (o c f z t : Nat) :
    V.D (fun b => Lookup V (b o) (b c) (b f) (b z) (b t)) := by
  unfold Lookup
  repeat first | apply probe_def | apply D.orderedEq | apply D.both | apply D.some

theorem lookup_iff (V : ZFCModel.{0}) (f p s H t : V.obj) :
    Lookup V V.omega (C V) f (V.ordered p (V.ordered s H)) t ↔
      Probe V V.omega (C V) f p s H t := by
  constructor
  · rintro ⟨_,_,_,_,a,b,d⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) b
    exact d
  exact fun d => ⟨_,_,_,_,rfl,rfl,d⟩

end IU13B2.Dyadic.InternalTree.Loom
