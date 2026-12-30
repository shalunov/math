import IU13BNativeRule5ParseEdges
import IU13BNativeRule5ParseNames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 34000000
open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5.Scope
open _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}} {U P Raw Var F G : V.obj}

private theorem children (V : ZFCModel.{0}) :
    V.mem (tag V 5) (child V) ∧ V.mem (tag V 6) (child V) ∧ V.mem (tag V 7) (child V) :=
  ⟨(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
    (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
      (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
    (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩⟩

/-- The equation on the typed domain. No condition is placed on junk
pairs outside that domain for auxiliary tables in the scoped formula. -/
def FreeEquation (V : ZFCModel.{0}) (Raw Var F : V.obj) :=
  ∀ c, V.mem c Raw → ∀ j, V.mem j V.omega →
    (V.atPair F c j ↔ freeStep V V.omega (tag V 5) (tag V 6) (tag V 7) Raw Var F c j)

private theorem free_subset (sy : Syntax V P Raw) (f : FreeEquation V Raw Var F)
    (g : FreeEquation V Raw Var G) {c j : V.obj}
    (cr : V.mem c Raw) (jw : V.mem j V.omega) (fj : V.atPair F c j) : V.atPair G c j := by
  apply Classical.byContradiction
  intro gj
  obtain ⟨D,dd⟩ := V.cut V.omega (push Raw (push V.omega (push F (V.env G))))
    (fun s => ∃ a e k i p b, V.mem a (s 1) ∧ V.mem b (s 2) ∧
      p = V.ordered e k ∧ a = V.ordered p i ∧ V.atPair k i (s 0) ∧
      V.atPair (s 3) a b ∧ ¬ V.atPair (s 4) a b) (by sets16410)
  change ∀ n, V.mem n D ↔ V.mem n V.omega ∧ ∃ a e k i p b,
    V.mem a Raw ∧ V.mem b V.omega ∧ p = V.ordered e k ∧ a = V.ordered p i ∧
    V.atPair k i n ∧ V.atPair F a b ∧ ¬ V.atPair G a b at dd
  have ne : D ≠ V.empty := by
    obtain ⟨e,k,i,_,km,iw,rfl,_⟩ := (sy.2 _).mp cr
    exact nonempty_set ((dd _).mpr ⟨(km.2 _ iw).1,_,e,k,i,_,j,cr,jw,rfl,rfl,
      (km.2 _ iw).2,fj,gj⟩)
  obtain ⟨n,nd,least⟩ := V.laws.foundation D ne
  obtain ⟨_,a,e,k,i,p,b,ar,bw,rfl,rfl,ki,fb,gb⟩ := (dd _).mp nd
  obtain ⟨em,km,_,rk,_⟩ := decode_raw sy ar
  have prior {d t z : V.obj} (tc : V.mem t (child V)) (rd : rootChild V (raw V e k i) t d)
      (dr : V.mem d Raw) (zw : V.mem z V.omega) (fz : V.atPair F d z) : V.atPair G d z := by
    obtain ⟨l,rfl,edge⟩ := root_child_iff.mp rd
    obtain ⟨mw,kl⟩ := km.2 _ (edge_bounds sy.1 em edge).2.2
    apply Classical.byContradiction
    intro gz
    exact least _ (rk _ _ _ _ _ tc edge ki kl)
      ((dd _).mpr ⟨mw,_,e,k,l,_,z,dr,zw,rfl,rfl,kl,fz,gz⟩)
  apply gb
  apply (g _ ar _ bw).mpr
  rcases (f _ ar _ bw).mp fb with atom|⟨d,dr,h,r⟩|⟨d,dr,z,zw,h,eq,r⟩
  · exact .inl atom
  · refine .inr (.inl ⟨d,dr,h,?_⟩)
    exact h.elim (fun u => prior (children V).1 u dr bw r)
      (fun u => prior (children V).2.1 u dr bw r)
  · exact .inr (.inr ⟨d,dr,z,zw,h,eq,prior (children V).2.2 h dr zw r⟩)

/-- Minimal disagreement rank is selected inside V. This works even
when the parser has nonstandard internal height. -/
theorem free_agree (sy : Syntax V P Raw) (f : FreeEquation V Raw Var F)
    (g : FreeEquation V Raw Var G) {c j : V.obj} (cr : V.mem c Raw) (jw : V.mem j V.omega) :
    V.atPair F c j ↔ V.atPair G c j :=
  ⟨free_subset sy f g cr jw,free_subset sy g f cr jw⟩

theorem RawFree.eqn (f : RawFree V Raw Var F) : FreeEquation V Raw Var F :=
  fun _ cr _ jw => f.2 _ _ cr jw

theorem raw_free_unique (sy : Syntax V P Raw) (f : RawFree V Raw Var F)
    (g : RawFree V Raw Var G) : F = G := by
  apply V.laws.ext
  intro p
  constructor
  · intro pf
    obtain ⟨_,_,cr,jw,rfl⟩ := f.1 _ pf
    exact (free_agree sy f.eqn g.eqn cr jw).mp pf
  · intro pg
    obtain ⟨_,_,cr,jw,rfl⟩ := g.1 _ pg
    exact (free_agree sy f.eqn g.eqn cr jw).mpr pg

theorem parse_unique {Raw' : V.obj} (tr : V.isTrans U)
    (ru : V.mem Raw U) (ru' : V.mem Raw' U) (sy : Syntax V P Raw)
    (p : Parse V U V.omega (V.power P) (child V) (masks V) Raw') : Raw' = Raw := by
  have h := parse_of_syntax tr sy
  exact V.laws.ext _ _ fun _ =>
    ⟨fun x => (h _ (tr _ ru' _ x)).mpr ((p _ (tr _ ru' _ x)).mp x),
     fun x => (p _ (tr _ ru _ x)).mpr ((h _ (tr _ ru _ x)).mp x)⟩

theorem packets_unique {Low EncName t Vt q C C' : V.obj}
    (tr : V.isTrans U) (cu : V.mem C U) (cu' : V.mem C' U)
    (sy : Syntax V P Raw) (f : FreeEquation V Raw Var F) (g : FreeEquation V Raw Var G)
    (p : Packets V U V.omega Low EncName t Vt Raw F q C)
    (p' : Packets V U V.omega Low EncName t Vt Raw G q C') : C = C' := by
  have read (x) (xu : V.mem x U) : V.mem x C ↔ V.mem x C' := by
    rw [p x xu,p' x xu]
    exact exists_congr fun _ => and_congr_right fun cr => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun _ => imp_congr_right fun jw =>
          imp_congr (free_agree sy f g cr jw) Iff.rfl
  exact V.laws.ext _ _ fun _ =>
    ⟨fun x => (read _ (tr _ cu _ x)).mp x,fun x => (read _ (tr _ cu' _ x)).mpr x⟩

end IU13B1.RankClock.Rule5.Scope
