import IU13BNativeRule5CofinalHistory
import IU13BNativeRule5Delta

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Distinguish the free-slot cut at the upper rank from its minus
type at the lower rank. The bank used for choosing τ is the lower one.
Relativization of the registered syntax is an additional obligation. -/
theorem cofinal_lower_history
    {δ H Raw Names Pack Pool Hist Length Prev Subtypes Dom Types hist rankX F Free q : V.obj}
    (S h SLow a : V.obj) (wood : Woodin V δ) (lev : levels V δ H)
    (rawδ : V.mem Raw (V.app H δ)) (prod : V.Product Raw Names Pack)
    (names : ∀ m, V.mem m Names → ∃ D, V.sub D V.omega ∧ V.Map m D Pool)
    (lengths : V.Map Length Hist V.omega) (hh : V.mem hist Hist)
    (dm : V.Map Dom Types δ)
    (sm : V.Map (V.app Subtypes hist) (V.app Length hist) Types)
    (prev : V.app Length hist ≠ V.empty → V.mem (V.app Prev hist) Types)
    (xd : V.mem rankX δ)
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (qw : V.mem q V.omega) :
    ∃ L B R P Lq Bq Lower Truth Cut Signed,
      V.Map L δ (V.power Pack) ∧ V.Map B δ (V.power Pack) ∧
      (∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔
        V.mem p Pack ∧ ordinaryFrozenLanguagePair V (V.app H i) i p) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app L i) S h (V.app B i)) ∧
      V.sub R Raw ∧ V.Product R Names P ∧
      (∀ p, V.mem p P ↔ V.mem p Pack ∧ Rule5FreeInPrefix V Free p q) ∧
      V.Map Lq δ (V.power P) ∧ V.Map Bq δ (V.power P) ∧
      (∀ i, V.mem i δ →
        (∀ p, V.mem p (V.app Lq i) ↔ V.mem p (V.app L i) ∧ Rule5FreeInPrefix V Free p q) ∧
        (∀ p, V.mem p (V.app Bq i) ↔ V.mem p (V.app B i) ∧ Rule5FreeInPrefix V Free p q)) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) S h (V.app Bq i)) ∧
      V.Map Lower δ (V.power P) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) SLow a (V.app Lower i)) ∧
      (∀ p i, V.mem (V.ordered p i) Truth ↔
        V.mem i δ ∧ V.mem p (V.app Lq i) ∧ V.atPair SLow p a) ∧
      (∀ p, V.mem p Cut ↔ V.mem p P ∧ V.mem p (V.app H δ)) ∧
      FrozenTags V Cut Truth V.empty V.one Signed ∧ V.sub Signed (V.app H δ) ∧
      ∀ ζ, V.mem ζ δ →
        ∃ τ W, V.mem ζ τ ∧ V.mem τ δ ∧ Inaccessible V τ ∧
          StrongBelow V δ Signed τ ∧ levels V τ W ∧ V.mem Raw (V.app W τ) ∧
          ((V.app Length hist = V.empty ∧ V.mem rankX τ) ∨
            (V.app Length hist ≠ V.empty ∧
              ∃ d, V.atPair Dom (V.app Prev hist) d ∧ V.mem d τ)) ∧
          (∀ l, V.mem l (V.app Length hist) →
            ∃ d, V.atPair Dom (V.app (V.app Subtypes hist) l) d ∧ V.mem d τ) ∧
          V.mem (V.app L τ) (V.app H δ) ∧ V.mem (V.app B τ) (V.app H δ) ∧
          (∀ b, V.sub b (V.app B τ) → V.mem (token V τ q b) (V.app H δ)) ∧
          V.mem (V.app Lq τ) (V.app H δ) ∧ V.mem (V.app Bq τ) (V.app H δ) ∧
          V.mem (V.app Lower τ) (V.app H δ) ∧
          ∀ i, V.mem i δ → ∃ α,
            V.mem i α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
            V.mem (V.succ (V.succ (V.succ α))) δ ∧
            Strength V δ Signed τ (V.succ (V.succ (V.succ α))) := by
  obtain ⟨L,_,R,P,Lq,Lower,Truth,Cut,Signed,lm,_,full,_,sub,pr,pc,ls,lowMap,agree,
    lowTruth,rows,oldcut,tags,bank,choose⟩ :=
    cofinal_dcp_history SLow a wood lev rawδ prod names lengths hh dm sm prev xd lift qw
  obtain ⟨_,prod0⟩ := V.cartesian Pack δ
  obtain ⟨_,prod1⟩ := V.cartesian P δ
  obtain ⟨B,_,bm,_,truth,_⟩ := actual_rank_type_bank (S := S) (a := h) lm prod0
  obtain ⟨Bq,_,bs,_,small,_⟩ := actual_rank_type_bank (S := S) (a := h) ls prod1
  refine ⟨L,B,R,P,Lq,Bq,Lower,Truth,Cut,Signed,lm,bm,full,truth,sub,pr,pc,ls,bs,
    ?_,small,lowMap,lowTruth,rows,oldcut,tags,bank,?_⟩
  · intro i id
    refine ⟨(agree _ id).1,fun p => ?_⟩
    rw [small _ id,(agree _ id).1,truth _ id]
    exact ⟨fun ⟨⟨x,y⟩,z⟩ => ⟨⟨x,z⟩,y⟩,fun ⟨⟨x,y⟩,z⟩ => ⟨⟨x,z⟩,y⟩⟩
  intro ζ zd
  obtain ⟨τ,W,zt,td,ht,strong,wt,rawT,growth,earlier,lδ,_,_,lqδ,lowerδ,supports⟩ :=
    choose ζ zd
  have bδ := rank_subset_mem lev lδ (show V.sub (V.app B τ) (V.app L τ) from
    fun p hp => ((truth _ td p).mp hp).1)
  have bqδ := rank_subset_mem lev lqδ (show V.sub (V.app Bq τ) (V.app Lq τ) from
    fun p hp => ((small _ td p).mp hp).1)
  refine ⟨τ,W,zt,td,ht,strong,wt,rawT,growth,earlier,lδ,bδ,?_,lqδ,bqδ,lowerδ,supports⟩
  · intro x sb
    have ha := wood.1
    have od := ha.1.1
    have succ := inaccessible_no_last_rank ha
    have ar := lev.ordinals od (at_top _ _) _ (od.1 _ ha.2.1 _ (V.laws.infinity.1.2 _ qw))
    exact rank_limit_closed_ordered lev od succ (lev.ordinals od (at_top _ _) _ td)
      (rank_limit_closed_ordered lev od succ ar (rank_subset_mem lev bδ sb))

def RankCofinalAt (V : ZFCModel.{0}) (U a δ : V.obj) :=
  ∃ f, V.mem f U ∧ V.Map f a δ ∧
    ∀ x, V.mem x δ → ∃ i y, V.mem i a ∧ V.mem y δ ∧ V.atPair f i y ∧
      (x = y ∨ V.mem x y)


def RankPowerAt (V : ZFCModel.{0}) (U a p : V.obj) :=
  ∀ x, V.mem x U → (V.mem x p ↔ V.sub x a)


def RankInaccessibleAt (V : ZFCModel.{0}) (U δ : V.obj) :=
  V.Ordinal δ ∧
    (∃ a, V.mem a δ ∧ (∃ k, V.mem k a) ∧
      ∀ i, V.mem i a → ∃ j, V.mem j a ∧ V.mem i j) ∧
    ∀ a, V.mem a δ → ¬ RankCofinalAt V U a δ ∧
      ∃ p, V.mem p U ∧ RankPowerAt V U a p ∧
        ∃ b, V.mem b δ ∧ ∃ f, V.mem f U ∧ V.Map f p b ∧ V.InjOn f p


theorem native_rank_inaccessible_true
    {U δ W : V.obj} (h : Inaccessible V δ) (w : levels V δ W)
    (inc : V.sub (V.app W δ) U) :
    RankInaccessibleAt V U δ := by
  refine ⟨h.1.1,⟨V.omega,h.2.1,⟨V.empty,V.laws.infinity.1.1⟩,
    fun i iw => ⟨V.succ i,V.laws.infinity.1.2 _ iw,at_top _ _⟩⟩,?_⟩
  intro a ad
  refine ⟨?_,?_⟩
  · rintro ⟨f,_,fm,co⟩
    apply h.2.2.1.2.2 a ad
    refine ⟨f,fm,?_⟩
    intro x xd
    obtain ⟨i,j,ia,_,ij,cmp⟩ := co _ xd
    exact ⟨i,ia,(map_at fm ij).symm ▸ cmp⟩
  · have ar := w.ordinals h.1.1 (at_top _ _) _ ad
    have pr := rank_power_mem h w ar
    obtain ⟨b,bd,f,m,inj⟩ := h.2.2.2 a ad
    have br := w.ordinals h.1.1 (at_top _ _) _ bd
    have fr := rank_map_mem h w pr br m
    exact ⟨V.power a,inc _ pr,fun x _ => V.laws.power_spec _ _,b,bd,f,inc _ fr,m,inj⟩

end IU13B1.RankClock.Rule5
