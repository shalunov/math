import SINSplitWord16410

/-! Actual model sets of finite words and freely reduced words. The
lengths are members of the model's own omega. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def Reduced (M : ZFCModel.{0}) (opp f : M.obj) : Prop :=
  ∀ i j x y, j = M.succ i → M.atPair f i x → M.atPair f j y → ¬M.atPair opp x y

theorem dReduced (M : ZFCModel.{0}) (opp f : Nat) :
    M.D (fun s => Reduced M (s opp) (s f)) := by
  unfold Reduced
  sets16410

def Code (M : ZFCModel.{0}) (A o opp w : M.obj) : Prop :=
  ∃ n f, w = M.ordered n f ∧ M.mem n o ∧ M.Map f n A ∧ Reduced M opp f

theorem dCode (M : ZFCModel.{0}) (A o opp w : Nat) :
    M.D (fun s => Code M (s A) (s o) (s opp) (s w)) := by
  unfold Code
  apply D.some
  apply D.some
  exact (D.orderedEq M (w+2) 1 0).both ((D.atom M 1 (o+2)).both
    ((D.graph M 0 1 (A+2)).both (dReduced M (opp+2) 0)))

theorem code_read {A o opp n f : M.obj} :
    Code M A o opp (M.ordered n f) ↔ M.mem n o ∧ M.Map f n A ∧ Reduced M opp f := by
  constructor
  · rintro ⟨k,g,e,hk,hg,red⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact ⟨hk,hg,red⟩
  · exact fun ⟨hn,hf,r⟩ => ⟨n,f,rfl,hn,hf,r⟩

/-- Collect all the internally finite reduced-word codes in one actual
object, including words of any model-internal finite length. -/
theorem carrier (A opp : M.obj) :
    ∃ W, ∀ w, M.mem w W ↔ Code M A M.omega opp w := by
  obtain ⟨F,hF⟩ := M.cartesian M.omega A
  obtain ⟨P,hP⟩ := M.cartesian M.omega (M.power F)
  obtain ⟨W,hW⟩ := M.cut P (push A (push M.omega (M.env opp)))
    (fun s => Code M (s 1) (s 2) (s 3) (s 0)) (dCode M 1 2 3 0)
  change ∀ w, M.mem w W ↔ M.mem w P ∧ Code M A M.omega opp w at hW
  refine ⟨W,fun w => (hW w).trans ⟨And.right,?_⟩⟩
  intro code
  refine ⟨?_,code⟩
  obtain ⟨n,f,rfl,hn,hf,_⟩ := code
  refine (hP _).mpr ⟨n,f,hn,(M.laws.power_spec _ _).mpr ?_,rfl⟩
  intro t ht
  obtain ⟨i,hi,e⟩ := hf.1 _ ht
  exact (hF _).mpr ⟨i,_,M.omega_ord.1 _ hn _ hi,(hf.2 _ hi).1,e⟩

theorem empty_map (A : M.obj) : M.Map M.empty M.empty A :=
  ⟨fun _ h => (M.laws.empty_spec _ h).elim,fun _ h => (M.laws.empty_spec _ h).elim⟩

theorem empty_code (A opp : M.obj) : Code M A M.omega opp (M.ordered M.empty M.empty) :=
  (code_read (M := M)).mpr ⟨M.laws.infinity.1.1,empty_map A,
    fun i _ x _ _ h => (M.laws.empty_spec (M.ordered i x) h).elim⟩

def Prefix (M : ZFCModel.{0}) (f g : M.obj) : Prop :=
  ∀ i a, M.atPair f i a → M.atPair g i a

theorem dPrefix (M : ZFCModel.{0}) (f g : Nat) :
    M.D (fun s => Prefix M (s f) (s g)) := by unfold Prefix; sets16410

theorem prefix_of_reads {A n k f g : M.obj}
    (hf : M.Map f n A) (hg : M.Map g k A) (sub : M.sub n k)
    (read : ∀ i, M.mem i n → M.app f i = M.app g i) : Prefix M f g := by
  intro i z p
  have iN := (pair_domain hf p).1
  exact ((read i iN).symm.trans (map_at hf p)) ▸ (hg.2 _ (sub _ iN)).2

theorem prefix_unique {A n k f g h : M.obj} (F : M.Map f n A) (G : M.Map g n A)
    (H : M.Map h k A) (a : Prefix M f h) (b : Prefix M g h) : f = g := by
  have same (i : M.obj) (hi : M.mem i n) : M.app f i = M.app g i :=
    (map_at H (a _ _ (F.2 i hi).2)).symm.trans (map_at H (b _ _ (G.2 i hi).2))
  apply M.laws.ext
  intro u
  constructor
  · intro hu
    obtain ⟨i,hi,e⟩ := F.1 _ hu
    rw [e,same _ hi]
    exact (G.2 _ hi).2
  · intro hu
    obtain ⟨i,hi,e⟩ := G.1 _ hu
    rw [e,← same _ hi]
    exact (F.2 _ hi).2

/-- Appending one letter produces the actual successor-length graph,
with exact reads of old positions and the checked new final position. -/
theorem append_map {A n f a : M.obj} (F : M.Map f n A) (an : M.mem a A) :
    ∃ g, M.Map g (M.succ n) A ∧ Prefix M f g ∧ M.atPair g n a := by
  let X i y := (M.mem i n ∧ M.atPair f i y) ∨ (i = n ∧ y = a)
  obtain ⟨g,rel⟩ := M.relate (M.succ n) A (push n (push f (M.env a)))
    (fun s => (M.mem (s 0) (s 2) ∧ M.atPair (s 3) (s 0) (s 1)) ∨ (s 0 = s 2 ∧ s 1 = s 4))
    (by sets16410)
  change M.Rel (M.succ n) A g X at rel
  obtain ⟨gm,read⟩ := Rel.map rel (fun i hi => by
    rcases (M.mem_succ _ _).mp hi with ht|rfl
    · refine ⟨_,(F.2 _ ht).1,.inl ⟨ht,(F.2 _ ht).2⟩,?_⟩
      rintro y _ (⟨_,p⟩|⟨rfl,_⟩)
      · exact (map_at F p).symm
      · exact (not_self M _ ht).elim
    · refine ⟨a,an,.inr ⟨rfl,rfl⟩,?_⟩
      rintro y _ (⟨h,_⟩|⟨_,rfl⟩)
      · exact (not_self M _ h).elim
      · rfl)
  exact ⟨g,gm,fun i z p => (rel.2 i z
    ((M.mem_succ _ _).mpr (.inl (pair_domain F p).1)) (pair_domain F p).2).mpr
      (.inl ⟨(pair_domain F p).1,p⟩),
    (rel.2 _ _ ((M.mem_succ _ _).mpr (.inr rfl)) an).mpr (.inr ⟨rfl,rfl⟩)⟩

theorem restrict_prefix {A n k f : M.obj} (hf : M.Map f k A) (sub : M.sub n k) :
    ∃ g, M.Map g n A ∧ Prefix M g f := by
  obtain ⟨g,hg,e⟩ := restrict_map hf sub
  exact ⟨g,hg,prefix_of_reads hg hf sub e⟩

theorem reduced_prefix {opp f g : M.obj} (h : Prefix M f g) (r : Reduced M opp g) :
    Reduced M opp f :=
  fun i j x y e p q => r i j x y e (h _ _ p) (h _ _ q)

end IU16410.FreeWord
