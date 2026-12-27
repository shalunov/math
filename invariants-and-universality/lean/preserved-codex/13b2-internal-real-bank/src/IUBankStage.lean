import IUBankProjection
/-! One cut for every earlier name, uniformly over all generics. -/

set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}


variable {P L I a N A F Y B Q C W : M.obj}

def atCut (M : ZFCModel.{u}) (Q I a W : M.obj) :=
  ∃ T, (∀ f, M.mem f T ↔ M.Map f I (M.power Q)) ∧ M.Map W a T

theorem truncate (hf : M.Map F M.omegaTwo Y) (ha : M.mem a M.omegaTwo)
    (good : ∀ x, M.mem x a → M.Map (M.app F x) I (M.power Q)) :
    ∃ W, atCut M Q I a W ∧ ∀ x, M.mem x a → M.app W x = M.app F x := by
  obtain ⟨T,hT⟩ := M.map_space I (M.power Q)
  obtain ⟨r,hr⟩ := M.relate a T (M.env F)
    (fun s => M.atPair (s 2) (s 0) (s 1)) (by int16410)
  change M.Rel a T r (M.atPair F) at hr
  obtain ⟨W,hW,t⟩ := select hr (fun x h =>
    ⟨_,(hT _).mpr (good x h),(hf.2 _ (M.laws.omegaTwo_spec.1.1.1 _ ha _ h)).2⟩)
  exact ⟨W,⟨T,hT,hW⟩,fun x h => (map_at hf (t _ h)).symm⟩

/-- A row of W at an index x < a is an internal family of sets of
conditions of the cut, with the original ambient-in-M compatibility. -/
def system (M : ZFCModel.{u}) (P L I N F B : M.obj) :=
  ∀ x, M.mem x M.omegaTwo →
    reduction M P L I (M.app N x) (M.app F x) ∧ bounded M (M.app F x) (M.app B x)

theorem cut_names (hf : M.Map F M.omegaTwo Y) (hb : M.Map B M.omegaTwo M.omegaTwo)
    (hn : system M P L I N F B) (ha : M.mem a M.omegaTwo)
    (cl : closedUnder M B a) (hq : Cut M P a Q) :
    ∃ W, atCut M Q I a W ∧
      ∀ x, M.mem x a → M.app W x = M.app F x ∧
        ∀ i, M.mem i I → thin M P L (M.app N x) i (M.app (M.app W x) i) := by
  have low := M.laws.omegaTwo_spec.1.1.1 _ ha
  have good (x) (h : M.mem x a) : M.Map (M.app F x) I (M.power Q) := by
    obtain ⟨⟨g,_⟩,b⟩ := hn x (low _ h)
    have bound := cl _ _ h (hb.2 _ (low _ h)).2
    refine ⟨g.1,?_⟩
    intro i hi
    obtain ⟨t,e⟩ := g.2 _ hi
    refine ⟨(M.laws.power_spec _ _).mpr ?_,e⟩
    intro p hp
    refine (hq _).mpr ⟨(M.laws.power_spec _ _).mp t _ hp,?_⟩
    exact fun z hz => M.laws.omegaTwo_spec.1.1.2.1 _ ha _ bound _ (b _ _ _ e hp _ hz)
  obtain ⟨W,m,eq⟩ := truncate hf ha good
  refine ⟨W,m,fun x hx => ⟨eq _ hx,?_⟩⟩
  rw [eq x hx]
  exact (hn x (low _ hx)).1.2

def readEarly (M : ZFCModel.{u}) (H : M.obj → Prop) (W x i : M.obj) :=
  ∃ p, H p ∧ M.mem p (M.app (M.app W x) i)

theorem read_cut (ho : OrderOn M P L) (hw : atCut M Q I a W)
    (t : ∀ x, M.mem x a → ∀ i, M.mem i I → thin M P L (M.app N x) i (M.app (M.app W x) i))
    {G : M.obj → Prop} (hg : Meets M P L G)
    (x) (hx : M.mem x a) (i) (hi : M.mem i I) :
    read M G (M.app N x) i ↔ readEarly M (fun p => G p ∧ M.mem p Q) W x i := by
  obtain ⟨T,hT,g⟩ := hw
  have m := (hT _).mp (g.2 _ hx).1
  have sub := (M.laws.power_spec _ _).mp (m.2 _ hi).1
  rw [agrees ho hg (t _ hx _ hi)]
  constructor
  · rintro ⟨p,gp,e⟩
    exact ⟨p,⟨gp,sub _ e⟩,e⟩
  · rintro ⟨p,⟨gp,_⟩,e⟩
    exact ⟨p,gp,e⟩

/-- Full internal stationary output, including each early name graph and
the restricted generic. The same F, B work for every club and every G. -/
theorem transfinite_bank (ho : OrderOn M P L) (hc : chain M P L)
    (hs : countableSupports M P) (hp : Projections M P L)
    (hi : M.Product M.omegaOne M.omega I) (hN : M.Map N M.omegaTwo A) :
    ∃ F Y B, M.Map F M.omegaTwo Y ∧ M.Map B M.omegaTwo M.omegaTwo ∧
      system M P L I N F B ∧
      ∀ C, Club M C → ∃ a Q W, M.mem a C ∧ M.Cofinality M.omegaOne a ∧
        closedUnder M B a ∧ Cut M P a Q ∧ atCut M Q I a W ∧
        (∀ x, M.mem x a → M.app W x = M.app F x) ∧
        ∀ G, Meets M P L G →
          Meets M Q L (fun p => G p ∧ M.mem p Q) ∧
          ∀ x, M.mem x a → ∀ i, M.mem i I →
            (read M G (M.app N x) i ↔ readEarly M (fun p => G p ∧ M.mem p Q) W x i) := by
  obtain ⟨F,Y,B,hf,hb,s⟩ := reduce_all ho hc hs (slot_bound hi) hN
  refine ⟨F,Y,B,hf,hb,s,?_⟩
  intro C club
  obtain ⟨a,ha,cf,cl⟩ := reflect_at club hb
  obtain ⟨Q,hq⟩ := cut_exists M P a
  obtain ⟨W,hw,t⟩ := cut_names hf hb s (club.sub _ ha) cl hq
  refine ⟨a,Q,W,ha,cf,cl,hq,hw,fun x h => (t x h).1,?_⟩
  exact fun _ hg => ⟨project hp (club.sub _ ha) hq hg,
    read_cut ho hw (fun x h => (t x h).2) hg⟩

end IU16410.ZFCModel.Bank13B2
