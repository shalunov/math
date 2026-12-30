import FirstJump.Minima.Internal.Jump
import FirstJump.Minima.Internal.Random
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
open Classical Computes RR.Internal
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {o a b c d f : Fn M}
variable {x y z r m U V W : Real M} {i j k n t s w : N M}

def CommonTest (y v : Real M) :=
  ∃ m, MartinLof y m ∧ RationalLeftCE y m ∧ TwoTests y v m

theorem commonRandom_of_jump (d : TLe (jump y) x) : CommonRandom y x := by
  obtain ⟨m,h⟩ := exists_randomMinimum y
  exact ⟨m,h.1,h.le_jump,h.le_jump.trans d⟩

theorem CommonRandom.nonBase (h : CommonRandom y x) : NonBase y x := by
  obtain ⟨r,u,b,t⟩ := h
  refine ⟨r,b,t,?_⟩
  rintro ⟨z,s,d⟩
  exact random_not_le (swap_random u s) d

/-- A single internal test code works in both oracles at every minimum.
The programs witnessing the two computations can have different indices. -/
theorem NonBase.same_enumeration (d : TLe y x) (h : NonBase y x) (u : RandomMinimum y m) :
    ∃ W, TLe W x ∧ TLe W (jump y) ∧ Budget W ∧ AllOpen W m := by
  obtain ⟨w,b,t,g⟩ := h
  have q : ¬ MartinLof (join y w) m := fun a => g ⟨m,a,b.trans u.jump_le⟩
  obtain ⟨r,p,_,s⟩ := universal (join y w)
  exact ⟨_,r.trans (join_le d t),r.trans (join_le (IU8114.le_jump _) b),p,
    not_not.mp (fun e => q ((s m).mpr e))⟩

theorem NonBase.twoTests (d : TLe y x) (h : NonBase y x) (u : RandomMinimum y m) :
    TwoTests y x m := by
  obtain ⟨W,a,b,t,e⟩ := h.same_enumeration d u
  exact ⟨W,W,uniform_of_le a,uniform_of_le b,t,fun n =>
    ⟨e n,fun k => ⟨finiteOpen 0,empty_legal k,fun _ p => (p.2 p.1).elim⟩⟩⟩

theorem NonBase.commonTest (d : TLe y x) (h : NonBase y x) : CommonTest y x := by
  obtain ⟨m,r⟩ := exists_randomMinimum y
  exact ⟨m,r.1,r.rational,h.twoTests d r⟩

variable {F : Real M → M.obj}

theorem i_to_ii (h : OnCone (At F (fun y v => TLe (jump y) v))) :
    Cofinal (At F CommonRandom) := by
  obtain ⟨b,hb⟩ := h
  intro a
  obtain ⟨v,e,d⟩ := hb (join a b) (join_r _ _)
  exact ⟨_,join_l _ _,v,e,commonRandom_of_jump d⟩

theorem ii_to_iii (h : Cofinal (At F CommonRandom)) :
    Cofinal (At F NonBase) := by
  intro b
  obtain ⟨y,hy,v,e,p⟩ := h b
  exact ⟨y,hy,v,e,p.nonBase⟩

theorem iii_to_iv (d : OnCone (At F TLe)) (h : Cofinal (At F NonBase)) :
    Cofinal (At F CommonTest) := by
  obtain ⟨b,hb⟩ := d
  intro a
  obtain ⟨y,hy,v,hv,p⟩ := h (join a b)
  obtain ⟨u,hu,c⟩ := hb y ((join_r _ _).trans hy)
  have g := c.trans ((degree_eq u v).mp (hu.symm.trans hv)).1
  exact ⟨y,(join_l _ _).trans hy,v,hv,p.commonTest g⟩

def Forward (F : Real M → M.obj) :=
  (OnCone (At F (fun y v => TLe (jump y) v)) → Cofinal (At F CommonRandom)) ∧
  (Cofinal (At F CommonRandom) → Cofinal (At F NonBase)) ∧
  (Cofinal (At F NonBase) → Cofinal (At F CommonTest))

theorem forward (d : OnCone (At F TLe)) : Forward F :=
  ⟨i_to_ii,ii_to_iii,iii_to_iv d⟩

/-- Receiver in the A.4.3 internal statement language. All forward
implications already hold before using determinacy and dependent choice. -/
theorem ad_forward :
    ∀ M : Model.{u}, AD M → DC M → ∀ F : Real M → M.obj,
      DegreeMap F → OnCone (At F TLe) → Forward F :=
  fun _ _ _ _ _ d => forward d

end FirstJump.Minima.Internal
