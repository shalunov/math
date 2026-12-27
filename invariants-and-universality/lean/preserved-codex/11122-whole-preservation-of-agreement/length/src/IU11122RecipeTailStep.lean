import IU11122RecipeTail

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

variable {π : V.obj}
variable (fam : BoxFamily V Z J R W π d M.val h P)
include fam

theorem BoxFamily.row_split (mp : V.Map p V.omega J) (tail : TailRecipe V P n p)
    (mr : V.Map r V.omega J) (rest : TailRecipe V P (V.succ n) r)
    (mn : V.mem n V.omega) (mi : V.mem i V.omega) :
    (V.app (V.app P n) i = openPad V ∧ V.app p i = V.app r i) ∨
    (V.app r i = openPad V ∧ V.app p i = V.app (V.app P n) i) := by
  by_cases pad : V.app (V.app P n) i = openPad V
  · refine .inl ⟨pad,?_⟩
    rcases tail _ _ (mp.2 _ mi).2 with ⟨k,kn,co⟩|⟨eq,no⟩
    · refine (fam.read_tail rest mr mi (n:=k) ?_ co).symm
      intro m
      rcases (V.mem_succ _ _).mp m with lt|rfl
      · exact kn lt
      have c := fam.active co
      exact c.2.2.2.2 (c.2.2.1.symm.trans pad)
    rcases rest _ _ (mr.2 _ mi).2 with ⟨k,kn,co⟩|⟨eq',_⟩
    · exact (no ⟨k,_,fun m => kn ((V.mem_succ _ _).mpr (.inl m)),co⟩).elim
    exact eq.trans eq'.symm
  have co : Contributes V P n i (V.app (V.app P n) i) :=
    ⟨_,mn,(fam.rows.2 _ mn).2,((fam.row mn).2 _ mi).2,pad⟩
  refine .inr ⟨?_,fam.read_tail tail mp mi (not_self V _) co⟩
  rcases rest _ _ (mr.2 _ mi).2 with ⟨k,kn,ck⟩|⟨eq,_⟩
  · have eq := fam.sched.only (fam.active ck).2.2.2.1 (fam.active co).2.2.2.1
    exact (kn ((V.mem_succ _ _).mpr (.inr eq))).elim
  exact eq

theorem BoxFamily.full_cover (mp : V.Map p V.omega J) (tail : TailRecipe V P V.empty p)
    (hs : ∀ y, V.mem y S ↔ SignedCut V y) (sub : V.sub Z S) : IntervalHits V Z p := by
  intro y my
  obtain ⟨n,hit⟩ := box_exhaustion ((hs _).mp (sub _ my))
  have row := fam.row n.num
  obtain ⟨i,a,b,mi,e,test⟩ :=
    ((clipped_recipe_iff (M:=M) (A:=n) fam.dy row fam.lengths).mp
      (fam.budget _ n.num)).2.1 _ my hit
  have co : Contributes V P n.val i (openPair V a b) :=
    ⟨_,n.num,(fam.rows.2 _ n.num).2,e,fun eq => tag_neq V (ordered_inj (M:=V) eq.symm).1⟩
  have val := (mp.2 _ mi).2
  rw [fam.read_tail tail mp mi (V.laws.empty_spec _) co] at val
  exact ⟨_,_,_,mi,val,test⟩

theorem BoxFamily.tail_step (hm : 0 < M) (mn : V.mem n V.omega) (mk : V.mem k V.omega)
    (mp : V.Map p V.omega J) (tail : TailRecipe V P n p) (tot : Totals V h p s)
    (mr : V.Map r V.omega J) (rest : TailRecipe V P (V.succ n) r) (tr : Totals V h r t)
    (bound : ¬V.mem (frac 1 (M*fam.dy.width (⟨n,mn⟩+1))) (V.app t k)) :
    ¬V.mem (frac 1 (M*fam.dy.width ⟨n,mn⟩)) (V.app s k) := by
  let a : N V := ⟨n,mn⟩
  obtain ⟨v,tv,ce⟩ := ((clipped_recipe_iff (M:=M) (A:=a) fam.dy (fam.row mn)
    fam.lengths).mp (fam.budget n mn)).1
  obtain ⟨_,mv⟩ := tv.1
  have top := ce _ _ mk (mv.2 _ mk).2
  have eq : M*fam.dy.width (a+1) = M*fam.dy.width a + M*fam.dy.width a :=
    by rw [fam.dy.step,mul_add]
  change ¬V.mem (frac 1 (M*fam.dy.width (a+1))) _ at bound
  rw [eq] at top bound
  exact split_bound (split_prefixes fam.catalog fam.lengths mp
    (fun _ mi => fam.row_split mp tail mr rest mn mi) tv tr tot mk)
    (times_pos hm (fam.dy.pos a)) top bound

end
end IU11122
