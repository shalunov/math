import IU13BNativeRule5OriginalGame
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.HistoryMark
variable {V : ZFCModel.{0}}

/- The branch and length predicates from the original native tree.
The three real predicates are written out as membership in P(ω). -/
def BitsAt (M : ZFCModel.{0}) (x n p : M.obj) :=
  M.sub p n ∧ ∀ i, M.mem i n → (M.mem i p ↔ M.mem i x)

def PackedGameBranch (M : ZFCModel.{0}) (κ T l r : M.obj) :=
  ∃ z a x f, M.mem z (M.power M.omega) ∧ M.mem a (M.power M.omega) ∧
    M.mem x (M.power M.omega) ∧ M.Map f M.omega κ ∧ ∀ n, M.mem n M.omega →
    ∃ l₀ r₀ z₀ u p g, BitsAt M l n l₀ ∧ BitsAt M r n r₀ ∧ BitsAt M z n z₀ ∧
      BitsAt M a n u ∧ BitsAt M x n p ∧ M.sub g f ∧ M.mem (PackNode M n l₀ r₀ z₀ u p g) T

def PackedLength (M : ZFCModel.{0}) (v n : M.obj) : Prop :=
  ∃ a b c d p, v = M.ordered a b ∧ a = M.ordered c d ∧ c = M.ordered n p

def Clocked (M : ZFCModel.{0}) (T D K : M.obj) :=
  ∀ v n, M.mem v T → M.mem n M.omega → PackedLength M v n → M.atPair K v (M.app D n)

theorem clocked_of_length {T D K L : V.obj}
    (lens : V.Rel T V.omega L (PackedLength V))
    (lm : V.Map L T V.omega) (km : V.Map K T V.omega)
    (clock : ∀ v, V.mem v T → V.app K v = V.app D (V.app L v)) :
    Clocked V T D K := by
  intro v n vt nw rn
  have e := (clock _ vt).trans (congrArg (V.app D) (map_at lm ((lens.2 _ _ vt nw).mpr rn)))
  exact e ▸ (km.2 _ vt).2

/-- The witness trace in the branch need only be a subgraph. Regularity
bounds its whole parent function even when the alphabet is δ itself. -/
theorem original_branch_node
    {δ W T D K κ x y m : V.obj} (d : Inaccessible V δ) (lev : levels V δ W)
    (clock : Clocked V T D K) (br : PackedGameBranch V κ T x y)
    (bound : V.sub κ δ ∨ V.sub T (V.app W δ)) (mw : V.mem m V.omega) :
    ∃ v l r z a p g, V.mem v (V.app W δ) ∧ v = PackNode V m l r z a p g ∧
      V.mem v T ∧ V.atPair K v (V.app D m) ∧ BitsAt V x m l ∧ BitsAt V y m r := by
  obtain ⟨_,_,_,f,_,_,_,fm,nodes⟩ := br
  obtain ⟨l,r,z,a,p,g,lb,rb,zb,ab,pb,sub,vt⟩ := nodes _ mw
  refine ⟨_,l,r,z,a,p,g,?_,rfl,vt,clock _ _ vt mw ⟨_,_,_,_,_,rfl,rfl,rfl⟩,lb,rb⟩
  rcases bound with sd | all
  · have fd : V.Map f V.omega δ :=
      ⟨fm.1,fun _ h => ⟨sd _ (fm.2 _ h).1,(fm.2 _ h).2⟩⟩
    obtain ⟨u,um,uid⟩ := Frame.identity_exists V
    have sm : Small V δ V.omega := ⟨V.omega,d.2.1,u,um,fun i j iw jw e =>
      (uid i iw).symm.trans (e.trans (uid j jw))⟩
    obtain ⟨b,bd,fb⟩ := small_bound d sm fd
    have fm' : V.Map f V.omega b := ⟨fm.1,fun i iw => ⟨fb i iw,(fm.2 _ iw).2⟩⟩
    have wr := rank_omega_mem d lev
    have gr := rank_subset_mem lev
      (rank_map_mem d lev wr (lev.ordinals d.1.1 (at_top _ _) b bd) fm') sub
    have pair {s t : V.obj} (sr : V.mem s (V.app W δ)) (tr : V.mem t (V.app W δ)) :=
      rank_limit_closed_ordered lev d.1.1 (inaccessible_no_last_rank d) sr tr
    have mr := lev.trans d.1.1 (at_top _ _) _ wr _ mw
    have bits {s : V.obj} (e : V.sub s m) := rank_subset_mem lev mr e
    exact pair (pair (pair mr (pair (bits pb.1) gr)) (pair mr (pair (bits pb.1) (bits ab.1))))
      (pair (bits lb.1) (pair (bits rb.1) (bits zb.1)))
  · exact all _ vt

end IU13B1.RankClock.Rule5.HistoryMark
