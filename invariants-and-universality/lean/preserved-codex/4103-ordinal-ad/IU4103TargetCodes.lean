import IU4103Caps
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

def indexHit (R g T i : V) := ∃ p S Z, p ∈ R ∧ rule p S T Z ∧ val g p i
def firstHit (R g T i : V) := indexHit R g T i ∧ ∀ k, k ∈ i → ¬ indexHit R g T k
def subsetCode (f w T z : V) := ∀ i, i ∈ z ↔ i ∈ w ∧ ∃ x, x ∈ T ∧ val f x i

def indexHitF (R g T i : Nat) : F :=
  (ex (ex (ex (both (.mem 2 (R+3)) (both (ruleF 2 1 (T+3) 0) (valF (g+3) 2 (i+3)))))))

theorem indexHitS (s : Nat → V) (R g T i : Nat) :
    sat (indexHitF R g T i) s ↔ indexHit (s R) (s g) (s T) (s i) := by
  simp only [indexHitF,indexHit,exS,andS,sat,ruleS,valS,push]

def firstHitF (R g T i : Nat) : F :=
  (both (indexHitF R g T i) (.all (.imp (.mem 0 (i+1)) (.imp (indexHitF (R+1) (g+1) (T+1) 0) (.bot)))))

theorem firstHitS (s : Nat → V) (R g T i : Nat) :
    sat (firstHitF R g T i) s ↔ firstHit (s R) (s g) (s T) (s i) := by
  simp only [firstHitF,firstHit,Not,andS,indexHitS,sat,push]

def subsetCodeF (f w T z : Nat) : F :=
  (.all (iffF (.mem 0 (z+1)) (both (.mem 0 (w+1)) (ex (both (.mem 0 (T+2)) (valF (f+2) 0 1))))))

theorem subsetCodeS (s : Nat → V) (f w T z : Nat) :
    sat (subsetCodeF f w T z) s ↔ subsetCode (s f) (s w) (s T) (s z) := by
  simp only [subsetCodeF,subsetCode,sat,iffS,andS,exS,valS,push]


/-- A well-ordering of arbitrary triples gives a well-ordering of their
exceptional targets, even when many different triples have the same T. -/
theorem targetRanks (H : ZF V) {R θ : V} (hr : rules R θ)
    (h : wellOrderable R) (Q a : V) :
    ∃ β, ord β ∧ emb (exceptional Q a R) (el β) := by
  obtain ⟨β,hβ,g,hg,inj⟩ := h
  have hit (T i : V) (p : indexHit R g T i) : i ∈ β := by
    obtain ⟨_,_,_,_,_,k⟩ := p
    exact (typed hg k).2
  obtain ⟨f,hf,e⟩ := makeGraph (B := el β) H (exceptionalSet H hr Q a)
    (firstHit R g) (ex (both (pairF 1 2 0) (firstHitF 3 4 2 0)))
    (push R (fun _ => g)) (by intros; simp only [exS,andS,pairS,firstHitS,push])
    (fun T i _ k => hit T i k.1) (by
      rintro T ⟨p,S,Z,hp,l,_⟩
      obtain ⟨i,k⟩ := total hg hp
      obtain ⟨D,d⟩ := sep H β (indexHit R g T) (indexHitF 1 2 3 0)
        (push R (push g (fun _ => T))) (by intro; simp only [indexHitS,push])
      obtain ⟨b,hb,bm⟩ := H.2.1 D (fun z => z i ((d i).mpr ⟨(typed hg k).2,p,S,Z,hp,l,k⟩))
      have fb : firstHit R g T b := ⟨((d b).mp hb).2,
        fun j jb x => bm j jb ((d j).mpr ⟨hit _ _ x,x⟩)⟩
      refine ⟨b,fun j => ⟨fun fj => ?_,fun eq => eq.symm ▸ fb⟩⟩
      rcases comparable H hβ (hit _ _ fj.1) (hit _ _ fb.1) with (jb|eq)|bj
      · exact (fb.2 j jb fj.1).elim
      · exact eq
      · exact (fj.2 b bj fb.1).elim)
  refine ⟨β,hβ,f,hf,?_⟩
  intro S T i hs ht
  obtain ⟨p,x,y,_,⟨b,u,m⟩,k⟩ := ((e S i).mp hs).2.1
  obtain ⟨q,z,t,_,⟨c,v,n⟩,l⟩ := ((e T i).mp ht).2.1
  have eq := inj p q i k l
  subst q
  have bc := (pairInj m n).2
  subst c
  exact (pairInj u v).1

theorem imageEmb (H : ZF V) {A : V → Prop} {f D : V} (hf : graph f A (el D))
    (inj : ∀ x y z, val f x z → val f y z → x = y) :
    ∃ U, sub U D ∧ emb A (el U) ∧ emb (el U) A := by
  obtain ⟨U,u⟩ := sep H D (fun z => ∃ x, val f x z)
    (ex (valF 2 0 1)) (fun _ => f) (by intro; simp only [exS,valS,push])
  have g : graph f A (el U) := by
    refine ⟨?_,hf.2⟩
    intro p hp
    obtain ⟨x,z,hx,hz,k⟩ := hf.1 p hp
    exact ⟨x,z,hx,(u z).mpr ⟨hz,x,p,hp,k⟩,k⟩
  refine ⟨U,fun z hz => ((u z).mp hz).1,⟨f,g,inj⟩,?_⟩
  obtain ⟨r,h,e⟩ := makeGraph (A := el U) (B := A) H ⟨U,fun _ => Iff.rfl⟩
    (fun z x => val f x z) (ex (both (pairF 1 2 0) (valF 3 0 2)))
    (fun _ => f) (by intros; simp only [exS,andS,pairS,valS,push])
    (fun _ _ _ v => (typed hf v).1) (by
      intro z hz
      obtain ⟨_,x,v⟩ := (u z).mp hz
      exact ⟨x,fun y => ⟨fun w => inj y x z w v,fun k => k.symm ▸ v⟩⟩)
  exact ⟨r,h,fun x y z p q => unique hf ((e x z).mp p).2 ((e y z).mp q).2⟩

theorem targetCoding (H : ZF V) {θ R w : V} (hr : rules R θ)
    (hc : emb (el θ) (el w)) (Q a : V) :
    ∃ U, (∀ z, z ∈ U → sub z w) ∧ emb (exceptional Q a R) (el U) ∧
      emb (el U) (exceptional Q a R) := by
  obtain ⟨f,hf,inj⟩ := hc
  obtain ⟨D,d⟩ := H.2.2.2.2.2.1 w
  obtain ⟨g,h,e⟩ := makeGraph (B := el D) H (exceptionalSet H hr Q a)
    (subsetCode f w) (ex (both (pairF 1 2 0) (subsetCodeF 3 4 2 0)))
    (push f (fun _ => w)) (by intros; simp only [exS,andS,pairS,subsetCodeS,push])
    (fun _ z _ k => (d z).mpr fun i hi => ((k i).mp hi).1) (by
      intro T _
      obtain ⟨z,k⟩ := sep H w (fun i => ∃ x, x ∈ T ∧ val f x i)
        (ex (both (.mem 0 2) (valF 3 0 1))) (push T (fun _ => f))
        (by intro; simp only [exS,andS,sat,valS,push])
      exact ⟨z,fun y => ⟨fun l => ext H fun i => (l i).trans (k i).symm,fun b => b.symm ▸ k⟩⟩)
  have recovers {T z : V} (v : val g T z) (x : V) : x ∈ T ↔ ∃ i, i ∈ z ∧ val f x i := by
    obtain ⟨⟨_,_,_,hp,r,_⟩,k⟩ := (e T z).mp v
    constructor
    · intro hx
      obtain ⟨i,vi⟩ := total hf ((ruleData hr hp r).2.1 _ hx)
      exact ⟨i,(k i).mpr ⟨(typed hf vi).2,x,hx,vi⟩,vi⟩
    · rintro ⟨i,hi,vi⟩
      obtain ⟨_,y,hy,vy⟩ := (k i).mp hi
      exact (inj y x i vy vi) ▸ hy
  obtain ⟨U,u,l,r⟩ := imageEmb H h (fun _ _ _ k t =>
    ext H fun x => (recovers k x).trans (recovers t x).symm)
  exact ⟨U,fun z hz => (d z).mp (u z hz),l,r⟩

/-- Only the single specific regularity consequence for subsets of internal
omega is needed in the second alternative. -/
def countableWOReals (w : V) : Prop :=
  ∀ U, (∀ z, z ∈ U → sub z w) → wellOrderable U → emb (el U) (el w)

theorem secondAlternative (H : ZF V) {θ R w : V} (hr : rules R θ)
    (hc : emb (el θ) (el w)) (hw : wellOrderable R) (reg : countableWOReals w)
    (Q a : V) : countablyManyNoMaxTargets w Q a R := by
  obtain ⟨U,u,l,r⟩ := targetCoding H hr hc Q a
  obtain ⟨β,b,e⟩ := targetRanks H hr hw Q a
  exact compose H l (reg U u ⟨β,b,compose H r e⟩)
end IU4103
