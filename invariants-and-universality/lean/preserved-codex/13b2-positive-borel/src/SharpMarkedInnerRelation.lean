import SharpMarkedInnerTarski
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop}

def sharpBPairAt (a b : Nat) (f : SharpBoundedFormula) : SharpBoundedFormula :=
  .someMem a (.someMem (b+1) ((sharpBOrdered 2 1 0).and f))

theorem sharp_bpair_at_sat (s : Nat → V.obj) (a b : Nat) (f : SharpBoundedFormula) :
    (sharpBPairAt a b f).sat V s ↔ ∃ x y, V.mem x (s a) ∧ V.mem y (s b) ∧
      s 0 = V.ordered x y ∧ f.sat V (push y (push x s)) := by
  unfold sharpBPairAt
  rw [SharpBoundedFormula.sat_someMem]
  exact ⟨fun ⟨x,hx,h⟩ => by
      obtain ⟨y,hy,e⟩ := (SharpBoundedFormula.sat_someMem _ _ _).mp h
      have e' := (SharpBoundedFormula.sat_and _ _ _).mp e
      exact ⟨x,y,hx,hy,(sharp_bordered_sat _ _ _ _).mp e'.1,e'.2⟩,
    fun ⟨x,y,hx,hy,e,f'⟩ => ⟨x,hx,(SharpBoundedFormula.sat_someMem _ _ _).mpr
      ⟨y,hy,(SharpBoundedFormula.sat_and _ _ _).mpr ⟨(sharp_bordered_sat _ _ _ _).mpr e,f'⟩⟩⟩⟩

theorem sharp_inner_relation (Z : SharpActualInnerZF V I) {A B : V.obj}
    (ac : I A) (bc : I B) (s : Nat → V.obj) (sc : ∀ n, I (s n)) (f : SharpBoundedFormula) :
    ∃ R, I R ∧ V.Rel A B R (fun x y => f.sat V (push y (push x (push (V.ordered x y)
      (push A (push B s)))))) := by
  obtain ⟨P,pc,pr⟩ := sharp_inner_product Z ac bc
  let w := push A (push B s)
  have wc (n : Nat) : I (w n) := by rcases n with _|_|n; exact ac; exact bc; exact sc n
  obtain ⟨R,rc,rr⟩ := sharp_inner_bounded_separation Z pc (sharpBPairAt 1 2 f) w wc
  refine ⟨R,rc,fun z h => (pr z).mp ((rr z).mp h).1,?_⟩
  intro x y xa yb
  constructor
  · intro h
    obtain ⟨x',y',_,_,eq,rf⟩ := (sharp_bpair_at_sat (push (V.ordered x y) w) 1 2 f).mp ((rr _).mp h).2
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact rf
  · intro rf
    exact (rr _).mpr ⟨(pr _).mpr ⟨x,y,xa,yb,rfl⟩,
      (sharp_bpair_at_sat (push (V.ordered x y) w) 1 2 f).mpr ⟨x,y,xa,yb,rfl,rf⟩⟩

def sharpBPushValue : SharpBoundedFormula :=
  (((SharpBoundedFormula.eq 1 5).and (.eq 0 6)).or
    (.someMem 7 ((sharpBSucc 2 0).and (sharpBAtPair 9 0 1))))

theorem sharp_inner_push_assignment (Z : SharpActualInnerZF V I) {U a x : V.obj}
    (uc : I U) (ac : I a) (xu : V.mem x U) (am : V.Map a V.omega U) :
    ∃ b, I b ∧ V.Map b V.omega U ∧ sharpAssignmentPush V a b x := by
  have oc := Z.ordinals _ V.omega_ord
  have xc := Z.transitive _ _ uc xu
  let s := push V.empty (push x (push V.omega (V.env a)))
  have sc (n : Nat) : I (s n) := by rcases n with _|_|_|n; exact Z.zero; exact xc; exact oc; exact ac
  -- Bounded relation compiler treats the pair's domain, codomain, and original pair as extra slots.
  obtain ⟨b,bc,br⟩ := sharp_inner_relation Z oc uc s sc
    (((SharpBoundedFormula.eq 1 5).and (.eq 0 6)).or
      (.someMem 7 ((sharpBSucc 2 0).and (sharpBAtPair 9 0 1))))
  change V.Rel V.omega U b (fun n y => _) at br
  let step (n y : V.obj) := (n = V.empty ∧ y = x) ∨
     ∃ i, V.mem i V.omega ∧ n = V.succ i ∧ V.atPair a i y
  have sem (n y : V.obj) :
      (((SharpBoundedFormula.eq 1 5).and (.eq 0 6)).or
        (.someMem 7 ((sharpBSucc 2 0).and (sharpBAtPair 9 0 1)))).sat V
        (push y (push n (push (V.ordered n y) (push V.omega (push U s))))) ↔ step n y := by
    rw [SharpBoundedFormula.sat_or,SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_someMem]
    exact or_congr Iff.rfl
      (exists_congr fun i => and_congr_right fun _ =>
        (SharpBoundedFormula.sat_and _ _ _).trans (and_congr (sharp_bsucc_sat _ _ _) (sharp_bat_pair_sat _ _ _ _)))
  have steps : V.Rel V.omega U b step :=
    ⟨br.1,fun n y no yu => (br.2 n y no yu).trans (sem n y)⟩
  obtain ⟨bm,read⟩ := steps.map (fun n no => by
    rcases V.pred n no with rfl|⟨i,io,rfl⟩
    · refine ⟨x,xu,.inl ⟨rfl,rfl⟩,?_⟩
      rintro y _ (⟨_,rfl⟩|⟨j,_,e,_⟩)
      · rfl
      · exact (V.succ_ne j e.symm).elim
    · refine ⟨_,(am.2 _ io).1,.inr ⟨i,io,rfl,(am.2 _ io).2⟩,?_⟩
      rintro y _ (⟨h,_⟩|⟨j,jo,e,jy⟩)
      · exact (V.succ_ne i h).elim
      · exact (map_at am ((V.succ_inj io jo e).symm ▸ jy)).symm)
  refine ⟨b,bc,bm,?_⟩
  exact ⟨(steps.2 _ _ V.laws.infinity.1.1 xu).mpr (.inl ⟨rfl,rfl⟩),fun n m y no ym ny => ym.symm ▸
    (steps.2 _ _ (V.laws.infinity.1.2 _ no) (pair_domain am ny).2).mpr (.inr ⟨n,no,rfl,ny⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
