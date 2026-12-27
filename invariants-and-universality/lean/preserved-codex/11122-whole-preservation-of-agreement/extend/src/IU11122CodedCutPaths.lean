import IU11122CutPaths

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

def RayValue (V : ZFCModel.{0}) (i q x : V.obj) :=
  (i = V.empty ∧ V.mem q x) ∨ (i ≠ V.empty ∧ UnderCode V x q)

def PathOpen (V : ZFCModel.{0}) (S Q g : V.obj) :=
  ∀ i q x u, V.mem q Q → V.mem x S → V.atPair g x u → RayValue V i q u →
    ∃ l r, LessQ V l r ∧ OpenTest V l r x ∧
      ∀ y v, V.mem y S → V.atPair g y v → OpenTest V l r y → RayValue V i q v

def PathEntry (V : ZFCModel.{0}) (S Q f x y g : V.obj) :=
  PathOpen V S Q g ∧ ∃ a b, V.atPair f x a ∧ V.atPair f y b ∧
    V.atPair g x a ∧ V.atPair g y b ∧
    ∀ z w, V.mem z S → V.atPair g z w → BetweenValues V a b w

theorem dPathEntry (V : ZFCModel.{0}) (S Q f x y g : Nat) :
    V.D (fun s => PathEntry V (s S) (s Q) (s f) (s x) (s y) (s g)) := by
  unfold PathEntry PathOpen RayValue BetweenValues
  repeat' first | apply dOpenTest | apply dLessQ | apply dUnderCode | apply D.atPair | apply D.sub | apply D.both | apply D.either | apply D.neg | apply D.imp | apply D.every | apply D.some | apply D.atom | apply lifteq | apply tIndex | apply tEmpty

theorem path_open_iff (sq : ∀ q, V.mem q Q ↔ SignedQ V q) (mg : V.Map g S S) :
    PathOpen V S Q g ↔ LineContinuous V S g := by
  constructor
  · intro h
    refine ⟨mg,?_⟩
    intro q mq
    constructor
    · intro x mx hit
      obtain ⟨l,r,lt,tst,all⟩ := h V.empty _ _ _ ((sq _).mpr mq) mx (mg.2 _ mx).2 (.inl ⟨rfl,hit⟩)
      exact ⟨l,r,lt,tst,fun _ my u => ((all _ _ my (mg.2 _ my).2 u).resolve_right
        (fun k => k.1 rfl)).2⟩
    intro x mx hit
    obtain ⟨l,r,lt,tst,all⟩ := h V.one _ _ _ ((sq _).mpr mq) mx (mg.2 _ mx).2
      (.inr ⟨one_ne V.laws,hit⟩)
    exact ⟨l,r,lt,tst,fun _ my u => ((all _ _ my (mg.2 _ my).2 u).resolve_left
      (fun k => one_ne V.laws k.1)).2⟩
  intro cont i q x u mq mx eu hit
  rw [← map_at mg eu] at hit
  obtain ⟨pos,neg⟩ := cont.2 _ ((sq _).mp mq)
  rcases hit with ⟨eq,h⟩|⟨ne,h⟩
  · obtain ⟨l,r,lt,tst,all⟩ := pos x mx h
    exact ⟨l,r,lt,tst,fun _ _ my ev v => .inl ⟨eq,by rw [← map_at mg ev]; exact all _ my v⟩⟩
  obtain ⟨l,r,lt,tst,all⟩ := neg x mx h
  exact ⟨l,r,lt,tst,fun _ _ my ev v => .inr ⟨ne,by rw [← map_at mg ev]; exact all _ my v⟩⟩

theorem path_entry_iff (sq : ∀ q, V.mem q Q ↔ SignedQ V q)
    (mf : V.Map f S S) (mg : V.Map g S S) (mx : V.mem x S) (my : V.mem y S) :
    PathEntry V S Q f x y g ↔ CutPath V S f x y g := by
  rw [PathEntry,path_open_iff sq mg]
  constructor
  · rintro ⟨ct,a,b,ea,eb,ga,gb,bet⟩
    exact ⟨ct,(map_at mg ga).trans (map_at mf ea).symm,(map_at mg gb).trans (map_at mf eb).symm,
      fun z mz => by rw [map_at mf ea,map_at mf eb]; exact bet _ _ mz (mg.2 _ mz).2⟩
  rintro ⟨ct,ea,eb,bet⟩
  exact ⟨ct,_,_,(mf.2 _ mx).2,(mf.2 _ my).2,ea ▸ (mg.2 _ mx).2,eb ▸ (mg.2 _ my).2,
    fun z _ mz ew => by rw [← map_at mg ew]; exact bet z mz⟩

end
end IU11122
