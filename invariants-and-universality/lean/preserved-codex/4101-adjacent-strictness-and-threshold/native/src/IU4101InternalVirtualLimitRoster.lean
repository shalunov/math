import IU4101InternalVirtualPath
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

def NaturalTrack (w A g b p : V) : Prop :=
  maps p w w ∧ maps b w A ∧ ∀ i x : V, val b i x ↔ ∃ n : V, val p i n ∧ val g n x

def naturalTrackF (w A g b p : Nat) : IU4102.F :=
  both (mapsF p w w) (both (mapsF b w A)
    (.all (.all (iffF (valF (b+2) 1 0)
      (ex (both (valF (p+3) 2 0) (valF (g+3) 0 1)))))))

theorem naturalTrackS (env : Nat → V) (w A g b p : Nat) :
    sat (naturalTrackF w A g b p) env ↔ NaturalTrack (env w) (env A) (env g) (env b) (env p) := by
  simp only [naturalTrackF,NaturalTrack,mapsS,andS,exS,iffS,valS,sat,push]

def SectionTrack (w A s b p : V) : Prop :=
  maps p w w ∧ maps b w A ∧ ∀ i n : V, val p i n ↔ ∃ x : V, val b i x ∧ val s x n

def sectionTrackF (w A s b p : Nat) : IU4102.F :=
  both (mapsF p w w) (both (mapsF b w A)
    (.all (.all (iffF (valF (p+2) 1 0)
      (ex (both (valF (b+3) 2 0) (valF (s+3) 0 1)))))))

theorem sectionTrackS (env : Nat → V) (w A s b p : Nat) :
    sat (sectionTrackF w A s b p) env ↔ SectionTrack (env w) (env A) (env s) (env b) (env p) := by
  simp only [sectionTrackF,SectionTrack,mapsS,andS,exS,iffS,valS,sat,push]

theorem sectionTrack_exists (H : ZF V) {w A s b : V}
    (sm : maps s A w) (bm : maps b w A) :
    ∃ p : V, ∀ q : V, SectionTrack w A s b q ↔ q = p := by
  obtain ⟨p,pm,ev⟩ := makeGraph (A := el w) (B := el w) H
    ⟨w,fun _ => Iff.rfl⟩ (fun i n => ∃ x, val b i x ∧ val s x n)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (valF 5 0 1)))))
    (push b fun _ => s) (by intros; simp only [exS,andS,pairS,valS,push])
    (fun _ _ _ ⟨_,_,v⟩ => (typed sm v).2) (by
      intro i iw
      obtain ⟨x,v⟩ := total bm iw
      obtain ⟨n,vn⟩ := total sm (typed bm v).2
      refine ⟨n,fun q => ⟨?_,fun e => ⟨x,v,e.symm ▸ vn⟩⟩⟩
      rintro ⟨a,ba,aq⟩
      have e := unique bm ba v
      subst a
      exact unique sm aq vn)
  have exactRead (i n : V) : val p i n ↔ ∃ x : V, val b i x ∧ val s x n :=
    (ev i n).trans ⟨And.right,fun h => ⟨(typed bm h.choose_spec.1).1,h⟩⟩
  exact ⟨p,fun q => ⟨fun h => graphValUnique H h.1 pm (fun i n =>
    (h.2.2 i n).trans (exactRead i n).symm),fun e => e.symm ▸ ⟨pm,bm,exactRead⟩⟩⟩

theorem sectionTrack_read {w A s g b p : V} (gm : maps g w A)
    (back : ∀ x n : V, val s x n → val g n x) (h : SectionTrack w A s b p) :
    NaturalTrack w A g b p := by
  refine ⟨h.1,h.2.1,fun i x => ?_⟩
  constructor
  · intro v
    obtain ⟨n,np⟩ := total h.1 (typed h.2.1 v).1
    obtain ⟨y,vy,ys⟩ := (h.2.2 i n).mp np
    exact ⟨n,np,unique h.2.1 vy v ▸ back y n ys⟩
  · rintro ⟨n,np,nx⟩
    obtain ⟨y,by',yn⟩ := (h.2.2 i n).mp np
    exact unique gm (back y n yn) nx ▸ by'

theorem collapsed_path_roster (H : ZF V) {w A K s f : V}
    (sm : maps s A w) (fm : maps f w K)
    (legal : ∀ b : V, b ∈ K → maps b w A) :
    ∃ D : V, graph D (el w) (fun p => maps p w w) ∧
      ∀ i p : V, val D i p ↔ i ∈ w ∧ ∃ b : V, val f i b ∧ SectionTrack w A s b p := by
  apply makeGraph H ⟨w,fun _ => Iff.rfl⟩ (fun i p => ∃ b : V, val f i b ∧ SectionTrack w A s b p)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (sectionTrackF 5 6 7 0 1)))))
    (push f (push w (push A fun _ => s)))
    (by intros; simp only [exS,andS,pairS,valS,sectionTrackS,push])
    (fun _ _ _ ⟨_,_,h⟩ => h.1)
  intro i iw
  obtain ⟨b,fb⟩ := total fm iw
  obtain ⟨p,one⟩ := sectionTrack_exists H sm (legal b (typed fm fb).2)
  exact ⟨p,fun q => ⟨fun ⟨b',fb',h⟩ => (one q).mp (unique fm fb' fb ▸ h),
    fun e => ⟨b,fb,(one q).mpr e⟩⟩⟩


theorem collapsed_address_limit_roster (H : ZF V)
    {w a A K L C E Q W R i g s f : V} (hw : omega w)
    (gm : maps g w A) (sm : maps s A w)
    (back : ∀ x n : V, val s x n → val g n x)
    (fm : maps f w K) (legal : ∀ b : V, b ∈ K → maps b w A)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (il : lim i) (hR : fam R (el i))
    (good : ∀ j h, val R j h → RankedRoster w C j h)
    (words : PhysicalWordBank w L i W) (dom : ∀ k, LadderDomain L i k ↔ k ∈ w) :
    ∃ D O : V, graph D (el w) (fun p => maps p w w) ∧
      AddressLimitRoster w C L W R i D O ∧
      ∀ k y : V, val O k y →
        ∃ b p : V, val f k b ∧ val D k p ∧ NaturalTrack w A g b p ∧
          PathOutput w L W R i p y := by
  obtain ⟨D,dm,src⟩ := collapsed_path_roster H sm fm legal
  obtain ⟨O,ho⟩ := actualAddressLimitRoster H hw lad tw ia il hR good words dom dm
  have hm := (ho O).mpr rfl
  refine ⟨D,O,dm,hm,fun k y hy => ?_⟩
  obtain ⟨_,p,dv,path⟩ := (hm.2 k y).mp hy
  obtain ⟨_,b,fv,track⟩ := (src k p).mp dv
  exact ⟨b,p,fv,dv,sectionTrack_read gm back track,path⟩

end IU4101InternalCollapse
