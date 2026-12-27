import IU13BGmSepGames
import IU13BLzIntervalsReduction

/-! Internal ordinal trees. A numeral at a node denotes a countable
ordinal according to the injection chosen in the model. Every finite
word is tested at all pairs of positions in the model's own order. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}

theorem first (M : ZFCModel.{u}) : M.InfiniteCard M.omegaOne :=
  ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩

theorem uncountable (M : ZFCModel.{u}) : ¬ M.AtMost M.omegaOne M.omega :=
  smaller M.laws.omegaOne_spec.1 M.laws.omegaOne_spec.2.1

def descending (M : ZFCModel.{u}) (e s : M.obj) :=
  (∀ i j, M.atPair s i j → ∃ β, M.atPair e β j) ∧
  ∀ i k j l β γ, M.atPair s i j → M.atPair s k l → M.mem i k →
    M.atPair e β j → M.atPair e γ l → M.mem γ β

def tree (M : ZFCModel.{u}) (d e x : M.obj) :=
  ∀ i, M.mem i x ↔ ∃ s, M.atPair d s i ∧ descending M e s

theorem descending.sub (a : descending M e s) (u : M.sub f s) : descending M e f :=
  ⟨fun _ _ h => a.1 _ _ (u _ h),
    fun _ _ _ _ _ _ h k => a.2 _ _ _ _ _ _ (u _ h) (u _ k)⟩

theorem tree_at (m : M.Map d F M.omega) (inj : M.InjOn d F) (t : tree M d e x)
    (p : M.atPair d s i) : M.mem i x ↔ descending M e s := by
  rw [t i]
  constructor
  · rintro ⟨r,g,h⟩
    exact (inj _ _ (pair_domain m g).1 (pair_domain m p).1
      ((map_at m g).trans (map_at m p).symm)) ▸ h
  · exact fun h => ⟨s,p,h⟩

theorem tree_valid (m : M.Map d F M.omega) (inj : M.InjOn d F) (t : tree M d e x) :
    valid M F d x := by
  intro s r i j _ _ u p q h
  exact (tree_at m inj t p).mpr (((tree_at m inj t q).mp h).sub u)

theorem no_branch (m : M.Map d F M.omega) (inj : M.InjOn d F) (t : tree M d e x)
    (w : M.Map e α M.omega) : ¬branch M M.omega d x := by
  rintro ⟨f,r,q⟩
  have desc (n) (hn : M.mem n M.omega) :
      ∃ s, M.Map s n M.omega ∧ M.sub s f ∧ descending M e s := by
    obtain ⟨s,i,l,h,a,v⟩ := q n hn
    exact ⟨s,l,h,(tree_at m inj t a).mp v⟩
  obtain ⟨B,k⟩ := M.cut α (push f (M.env e))
    (fun s => ∃ i j, M.atPair (s 1) i j ∧ M.atPair (s 2) (s 0) j) (by int16410)
  change ∀ β, M.mem β B ↔ M.mem β α ∧ ∃ i j, M.atPair f i j ∧ M.atPair e β j at k
  have nz : ∃ β, M.mem β B := by
    have z := M.laws.infinity.1.1
    obtain ⟨s,l,h,a⟩ := desc _ (M.laws.infinity.1.2 _ z)
    have p := (l.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2
    obtain ⟨β,j⟩ := a.1 _ _ p
    exact ⟨_,(k _).mpr ⟨(pair_domain w j).1,_,_,h _ p,j⟩⟩
  obtain ⟨_,z⟩ := nz
  obtain ⟨β,hβ,low⟩ := M.laws.foundation _ (nonempty_set z)
  obtain ⟨_,i,j,c,p⟩ := (k _).mp hβ
  have hi := (pair_domain r c).1
  have si := M.laws.infinity.1.2 _ hi
  obtain ⟨s,l,h,a⟩ := desc _ (M.laws.infinity.1.2 _ si)
  have u := (M.mem_succ i i).mpr (.inr rfl)
  have v := (l.2 i ((M.mem_succ _ _).mpr (.inl u))).2
  have y := (l.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2
  obtain ⟨γ,j'⟩ := a.1 _ _ y
  have eq := (map_at r c).symm.trans (map_at r (h _ v))
  rw [eq] at p
  exact low γ (a.2 _ _ _ _ _ _ v y u p j') ((k _).mpr
    ⟨(pair_domain w j').1,_,_,h _ y,j'⟩)

theorem tree_mem (m : M.Map d F M.omega) (inj : M.InjOn d F) (t : tree M d e x)
    (w : M.Map e α M.omega) (s : WF M F d W) : M.mem x W :=
  (s _).mpr ⟨(M.laws.power_spec _ _).mpr (fun i hi => by
    obtain ⟨_,p,_⟩ := (t i).mp hi
    exact (pair_domain m p).2),tree_valid m inj t,no_branch m inj t w⟩

end IU13B.ModelBT.Wadge.Rank
