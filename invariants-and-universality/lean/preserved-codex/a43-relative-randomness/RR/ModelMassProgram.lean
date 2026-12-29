import RR.ModelBriefCover
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {X U r : Real M} {k n m b v t w i : N M} {p : Op M} {f g : Fn M}

theorem counted_complete (u : ∀ r, Mask t (Cyl r m) ↔ stage U 0 m r)
    (h : VisibleMass U m k b (fun r => Hits p (data X r) i)) :
    ∃ n w A, m ≤ n ∧ Shows w X ∧
      stretch b n ≤ plus (stretch (count (Counted p m t n w i A)) k) (pow n) := by
  obtain ⟨a,P,d,l,g,e⟩ := h
  obtain ⟨z,c⟩ := brief_bound d l (fun r s => (g r s).2)
  let n := plus a (plus m z)
  have an : a ≤ n := leP _ _
  have mn : m ≤ n := ll (leP _ _) (leQ _ _)
  have zn : z ≤ n := ll (leQ _ _) (leQ _ _)
  obtain ⟨w,y,q⟩ := packed X n
  let T := fun v b => P (sample v) → localRule p n w i v b
  have t₀ : SeqDef M T := by
    intro Γ K v b j s
    apply D.imp (d (sampleD j))
    simpa only [lo_cp,hi_cp] using
      (localPC p (kon n) (kon w) (kon i) ident.left ident.right).localPred (j.cp s)
  obtain ⟨A,W⟩ := finite_witness t₀ (S (lastWord n)) (by
    intro v _
    by_cases b : P (sample v)
    · obtain ⟨a,j⟩ := (local_iff p i v y q).mpr
        (brief_transfer (c _ b) zn (fun _ _ => rfl))
      exact ⟨a,fun _ => j⟩
    exact ⟨0,fun v => (b v).elim⟩)
  have x : LocalPred M (Counted p m t n w i A) := by
    intro Γ H j b
    exact (levelD (Num.const n) b).and
      ((maskD (Num.const _) (cylD (sampleD b) (Num.const _))).and
        ((localPC p (kon n) (kon w) (kon i) ident ((kon A).look ident)).localPred b))
  refine ⟨n,w,A,mn,y,ll (visible_later d l e an) (monoL _ (stretch_mono _ ?_))⟩
  apply (size_card d n).subset (finite_level x (counted_level _ _ _ _ _ _ _))
  rintro v q
  obtain ⟨v₀,g₀⟩ := (slice_iff (l.upward an) v).mp q
  exact ⟨v₀,(u _).mpr (g _ g₀).1,W v (ltS.mpr (level_le _ _ v₀)) g₀⟩

theorem maskPC (a : Computes (Null M) f) (b : Computes (Null M) g) :
    Check (Null M) (fun i => Mask (f i) (g i)) :=
  (Check.lt b a.left).both (Check.eq (a.look b) (kon 0)).neg

theorem prefixPC (a : Computes (Null M) f) (m : N M) :
    Computes (Null M) (fun i => Cyl (sample (f i)) m) :=
  Computes.tab (r:=fun i => bit (sample (f i))) (kon m)
    (samplePC (a.ap ident.left) ident.right)

def block (p : Op M) (m t j : N M) :=
  Counted p m t (lo (hi j)) (lo (hi (hi j))) (lo j) (hi (hi (hi j)))

theorem blockPC (p : Op M) (m t : N M) :
    Computes (Null M) (fun z => count (block p m t z)) := by
  apply countLevelPC (T:=block p m t) _ ident.right.left
    (fun _ _ h => h.1)
  apply (levelPC ident.left.right.left ident.right).both
  apply (maskPC (kon t) (prefixPC ident.right m)).both
  exact localPC p ident.left.right.left ident.left.right.right.left ident.left.left ident.right
    (ident.left.right.right.right.look ident.right)

def massTest (p : Op M) (m t k b : N M) : Op M where
  live z :=
    let n := lo (hi z)
    m ≤ n ∧ stretch b n ≤ plus (stretch (count (block p m t z)) k) (pow n)
  need z := lo (hi (hi z))
  test := (Check.le (kon m) ident.right.left).both
    (Check.le (shiftPC (kon b) ident.right.left) ((shiftPC (blockPC p m t) (kon k)).add
      (shiftPC (kon 1) ident.right.left)))
  asks := ident.right.right.left

theorem massTest_spec (p : Op M) (X : Real M) (k b i : N M)
    (u : ∀ r, Mask t (Cyl r m) ↔ stage U 0 m r) :
    Hits (massTest p m t k b) X i ↔
      VisibleMass U m k b (fun r => Hits p (data X r) i) := by
  simp only [Hits,massTest,Fires,block,lo_cp,hi_cp]
  constructor
  · rintro ⟨z,⟨l,g⟩,a⟩
    exact counted_sound u l a g
  intro h
  obtain ⟨n,w,A,l,a,g⟩ := counted_complete (X:=X) (p:=p) (i:=i) u h
  exact ⟨cp n (cp w A),by simp only [lo_cp,hi_cp]; exact ⟨⟨l,g⟩,a⟩⟩

end RR.Internal.Representation
