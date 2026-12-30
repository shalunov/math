import IU13BMountPolicyCodeColumnGames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Frame.Uniform IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Pattern
set_option maxHeartbeats 37000000
set_option maxRecDepth 16000
variable {V : ZFCModel.{0}} {P Raw k X F N Var Global : V.obj}
variable {T T' : V.obj → V.obj → V.obj → Prop} {D D' : V.obj → Prop}

/-- One raw program is to work under every listed dictionary, including
at internal arities, and every tested rank. The dictionary is chosen
after allocating the program. -/
structure Stock (V : ZFCModel.{0}) (P Raw k X F N Var Global : V.obj) : Prop where
  sy : Syntax V P Raw
  ident : Identity V k
  book : ∀ m, V.mem m N → Family V P Raw k X F m Var Global
  vars : ∀ i, V.mem i V.omega → ∃ t, V.mem t V.omega ∧
    (∀ j, V.atPair Var t j ↔ j = i) ∧ (∀ m, V.mem m N → ∀ x, ¬ V.atPair m t x) ∧
      ∀ x, ¬ V.atPair Global t x

def Addr (V : ZFCModel.{0}) (Var N Global : V.obj)
    (v : V.obj → V.obj → V.obj) (D : V.obj → Prop) :=
  ∃ t, V.mem t V.omega ∧
    (∀ m, V.mem m N → ∀ U g, V.Map g V.omega U → ∀ x, Read V Var m Global g t x ↔ x = v m g) ∧
    ∀ j, V.mem j V.omega → V.atPair Var t j → D j

def Single (V : ZFCModel.{0}) (Raw k X F N : V.obj)
    (T : V.obj → V.obj → V.obj → Prop) (D : V.obj → Prop) :=
  ∀ e n, Rule5.Frame.Program V Raw k e n → ∃ a m i, Rule5.Frame.Program V Raw k a m ∧
    V.sub n m ∧ Extends V e n a ∧ V.mem i m ∧
    ∀ E l, Rule5.Frame.Program V Raw k E l → Extends V a m E → ∀ U S, V.atPair X U S →
      ∀ r, V.mem r N → (∀ g, V.Map g V.omega U → (V.atPair S (Rule5.Frame.packet V E k i r) g ↔ T r U g)) ∧
        ∀ j, V.mem j V.omega → V.atPair F (Rule5.Frame.raw V E k i) j → D j

theorem Single.change (em : Single V Raw k X F N T D)
    (h : ∀ U S, V.atPair X U S → ∀ r, V.mem r N → ∀ g, V.Map g V.omega U → (T r U g ↔ T' r U g))
    (b : ∀ j, V.mem j V.omega → D j → D' j) : Single V Raw k X F N T' D' := by
  intro e n p
  obtain ⟨a,m,i,r,sub,ext,im,rd⟩ := em e n p
  refine ⟨a,m,i,r,sub,ext,im,fun E l u v U S us d dn => ?_⟩
  obtain ⟨x,y⟩ := rd E l u v U S us d dn
  exact ⟨fun g gm => (x g gm).trans (h _ _ us _ dn _ gm),fun j jw z => b _ jw (y j jw z)⟩

theorem slot (s : Stock V P Raw k X F N Var Global) {i : V.obj} (iw : V.mem i V.omega) :
    Addr V Var N Global (fun _ g => V.app g i) (fun j => j = i) := by
  obtain ⟨t,tw,v,n,a⟩ := s.vars i iw
  refine ⟨t,tw,?_,fun j _ h => (v j).mp h⟩
  intro m mn _ g gm x
  constructor
  · rintro (⟨j,h,b⟩|b|b)
    · rw [(v j).mp h] at b
      exact (map_at gm b).symm
    · exact (n _ mn _ b).elim
    · exact (a _ b).elim
  · rintro rfl
    exact .inl ⟨_,(v _).mpr rfl,(gm.2 _ iw).2⟩

end Arena.Policies.NodeCode.Pattern
end IU13B1.Neeman
