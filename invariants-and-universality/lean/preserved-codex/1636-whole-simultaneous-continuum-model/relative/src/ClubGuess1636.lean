import ChainGuess1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}

def Club (V : ZFCModel.{0}) (C : V.obj) :=
  V.sub C V.omegaTwo ∧
  (∀ x, V.mem x V.omegaTwo → ∃ y, V.mem y C ∧ V.mem x y) ∧
  ∀ t, V.mem t V.omegaTwo → Limit V t →
    (∀ x, V.mem x t → ∃ y, V.mem y t ∧ V.mem y C ∧ V.mem x y) → V.mem t C

def ClubGuess (V : ZFCModel.{0}) (D : V.obj) :=
  V.Equinum D V.omegaTwo ∧ (∀ l, V.mem l D → Ladder V l) ∧
  ∀ C, Club V C → ∃ l, V.mem l D ∧ ∀ i, V.mem i V.omegaOne → V.mem (V.ev l i) C

theorem Guesses.full (s : Guesses V D) : V.Equinum D V.omegaTwo := by
  apply antisymm s.size
  have i := inf_sub (inf_one V) _ V.laws.infinity.1.1
  obtain ⟨Y,h,b⟩ := image_sub (F:=fun l => V.ev l V.empty)
    (fun t => t.ev (DF.const _ _)) D V.omegaTwo (fun _ u => ev_mem (s.shape _ u).1.1 i)
  have sub : V.sub Y V.omegaTwo := by
    intro y hy
    obtain ⟨l,hl,rfl⟩ := (h _).mp hy
    exact ev_mem (s.shape _ hl).1.1 i
  have bad : ¬V.AtMost D V.omegaOne := by
    intro j
    obtain ⟨x,hx,k⟩ := regular (inf_one V) V.laws.omegaTwo_spec sub (IU16410.ZFCModel.trans b j)
    obtain ⟨F,f,a⟩ := V.func V.omegaTwo V.omegaTwo (fun _ => x) (DF.const _ x) (fun _ _ => hx)
    obtain ⟨l,u,e⟩ := s.guesses _ f
    obtain ⟨y,hy⟩ := ((s.shape _ u).2 _ i).1
    have m := e _ i _ hy
    rw [a _ ((inf_two V).1.1.1 _ (ev_mem (s.shape _ u).1.1 i) _ hy)] at m
    exact IU16410.not_self V x ((inf_two V).1.1.2.1 _ hx _ (k _ ((h _).mpr ⟨_,u,rfl⟩)) _ m)
  obtain ⟨_,w,_,l⟩ := critical_size V.laws.omegaTwo_spec bad
  exact IU16410.ZFCModel.trans l (sub_bound w)

theorem Guesses.clubs (s : Guesses V D) : ClubGuess V D := by
  refine ⟨s.full,s.shape,?_⟩
  intro C c
  obtain ⟨R,r⟩ := V.defineRel V.omegaTwo V.omegaTwo
    (fun x y => V.mem y C ∧ V.mem x y) (by cells1634)
  obtain ⟨f,fm,k⟩ := select r (by
    intro x hx
    obtain ⟨y,hy,t⟩ := c.2.1 _ hx
    exact ⟨y,c.1 _ hy,hy,t⟩)
  obtain ⟨l,hl,t⟩ := s.guesses _ fm
  refine ⟨l,hl,?_⟩
  intro i hi
  have a := ev_mem (s.shape _ hl).1.1 hi
  apply c.2.2 _ a ((s.shape _ hl).2 _ hi)
  intro x hx
  have b := (inf_two V).1.1.1 _ a _ hx
  have w := t _ hi _ hx
  rw [ev_map fm b] at w
  exact ⟨_,w,k _ b⟩

end IU1636.Relative
