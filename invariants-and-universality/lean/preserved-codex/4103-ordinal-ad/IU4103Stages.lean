import IU4103Types
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

/-- Successor: testing eligibility does not put its witness in the result. -/
def eligible (J t i : V) := ∃ j, j ∈ J ∧ val j i t
def raise (J t h i y : V) :=
  (eligible J t i ∧ y = t) ∨ (¬ eligible J t i ∧ val h i y)

def eligibleF (J t i : Nat) : F :=
  (ex (both (.mem 0 (J+1)) (valF 0 (i+1) (t+1))))

theorem eligibleS (s : Nat → V) (J t i : Nat) :
    sat (eligibleF J t i) s ↔ eligible (s J) (s t) (s i) := by
  simp only [eligibleF,eligible,exS,andS,sat,valS,push]

def raiseF (J t h i y : Nat) : F :=
  (alt (both (eligibleF J t i) (.eq y t)) (both (.imp (eligibleF J t i) (.bot)) (valF h i y)))

theorem raiseS (s : Nat → V) (J t h i y : Nat) :
    sat (raiseF J t h i y) s ↔ raise (s J) (s t) (s h) (s i) (s y) := by
  simp only [raiseF,raise,Not,orS,andS,eligibleS,sat,valS]


theorem successorVector (H : ZF V) {θ J t h : V}
    (g : graph h (el θ) (fun y => le y t)) :
    ∃ j, graph j (el θ) (fun y => le y t) ∧
      ∀ i y, val j i y ↔ i ∈ θ ∧ raise J t h i y := by
  refine makeGraph (A := el θ) H ⟨θ,fun _ => Iff.rfl⟩ (raise J t h)
    (ex (both (pairF 1 2 0) (raiseF 3 4 5 2 0))) (push J (push t (fun _ => h)))
    (by intros; simp only [exS,andS,pairS,raiseS,push]) ?_ ?_
  · rintro i y _ (⟨_,e⟩|⟨_,k⟩)
    · exact .inr e
    · exact (typed g k).2
  · intro i hi
    by_cases e : eligible J t i
    · exact ⟨t,fun y => ⟨fun r => r.elim And.right (fun u => (u.1 e).elim),
        fun k => .inl ⟨e,k⟩⟩⟩
    · obtain ⟨y,k⟩ := g.2 i hi
      exact ⟨y,fun z => ⟨fun r => r.elim (fun u => (e u.1).elim) (fun l => (k z).mp l.2),
        fun l => .inr ⟨e,(k z).mpr l⟩⟩⟩

theorem reachesSuccessor (H : ZF V) {θ J b t h j S u : V} (ht : ord t)
    (step : succ b t) (s : sub S θ) (g : graph j (el θ) (fun y => le y t))
    (e : ∀ i y, val j i y ↔ i ∈ θ ∧ raise J t h i y)
    (k : ∀ w, w ∈ J → graph w (el θ) (fun y => le y t))
    (r : ∃ w, w ∈ J ∧ sup w S t) (p : sup j S u) : u = t := by
  obtain ⟨w,hw,q⟩ := r
  obtain ⟨i,y,si,iy,by'⟩ := (q b).mp ((step b).mpr (.inr rfl))
  have yt := (typed (k w hw) iy).2
  have z : y = t := by
    rcases yt with l|l
    · rcases (step y).mp l with yb|yb
      · exact (asymm H by' yb).elim
      · subst y; exact (asymm H by' by').elim
    · exact l
  subst y
  have it := (e i t).mpr ⟨s _ si,.inl ⟨⟨w,hw,iy⟩,rfl⟩⟩
  exact ext H fun x => ⟨subSup ht g p x,fun xt => (p x).mpr ⟨i,t,si,it,xt⟩⟩

/-- Pointwise maximum of the base and the sup of all previously
constructed coordinates strictly above the base. W is a family of vectors. -/
def contributes (W b i x : V) := ∃ n f y, val W n f ∧ val f i y ∧ b ∈ y ∧ x ∈ y
def combined (h W b t i y : V) :=
  ∀ x, x ∈ y ↔ x ∈ t ∧ (row h i x ∨ contributes W b i x)

def contributesF (W b i x : Nat) : F :=
  (ex (ex (ex (both (valF (W+3) 2 1) (both (valF 1 (i+3) 0) (both (.mem (b+3) 0) (.mem (x+3) 0)))))))

theorem contributesS (s : Nat → V) (W b i x : Nat) :
    sat (contributesF W b i x) s ↔ contributes (s W) (s b) (s i) (s x) := by
  simp only [contributesF,contributes,exS,andS,valS,sat,push]

def combinedF (h W b t i y : Nat) : F :=
  (.all (iffF (.mem 0 (y+1)) (both (.mem 0 (t+1)) (alt (rowF (h+1) (i+1) 0) (contributesF (W+1) (b+1) (i+1) 0)))))

theorem combinedS (s : Nat → V) (h W b t i y : Nat) :
    sat (combinedF h W b t i y) s ↔ combined (s h) (s W) (s b) (s t) (s i) (s y) := by
  simp only [combinedF,combined,sat,iffS,andS,orS,rowS,contributesS,push]


theorem limitVector (H : ZF V) {θ h W b t : V} (ht : ord t)
    (hh : graph h (el θ) (fun x => le x t))
    (g : ∀ n f, val W n f → graph f (el θ) (fun x => le x t)) :
    ∃ j, graph j (el θ) (fun x => le x t) ∧
      ∀ i y, val j i y ↔ i ∈ θ ∧ combined h W b t i y := by
  refine makeGraph (A := el θ) H ⟨θ,fun _ => Iff.rfl⟩ (combined h W b t)
    (ex (both (pairF 1 2 0) (combinedF 3 4 5 6 2 0)))
    (push h (push W (push b (fun _ => t))))
    (by intros; simp only [exS,andS,pairS,combinedS,push]) ?_ ?_
  · intro i y _ e
    have ty : sub y t := fun x hx => ((e x).mp hx).1
    have oy : ord y := by
      refine ⟨?_,fun x hx => ht.2 x (ty _ hx)⟩
      intro x hx z zx
      refine (e z).mpr ⟨ht.1 x (ty _ hx) z zx,?_⟩
      rcases ((e x).mp hx).2 with ⟨u,iu,xu⟩|⟨n,f,u,nf,iu,bu,xu⟩
      · have ou := (typed hh iu).2
        have tu : tr u := ou.elim (ht.2 _) (fun q => q.symm ▸ ht.1)
        exact .inl ⟨u,iu,tu x xu z zx⟩
      · have ou := (typed (g n f nf) iu).2
        have tu : tr u := ou.elim (ht.2 _) (fun q => q.symm ▸ ht.1)
        exact .inr ⟨n,f,u,nf,iu,bu,tu x xu z zx⟩
    rcases compareOrd H oy ht with l|l
    · exact l
    · exact (asymm H (ty _ l) (ty _ l)).elim
  · intro i _
    obtain ⟨y,k⟩ := sep H t (fun x => row h i x ∨ contributes W b i x)
      (alt (rowF 1 2 0) (contributesF 3 4 2 0))
      (push h (push i (push W (fun _ => b))))
      (by intro; simp only [orS,rowS,contributesS,push])
    exact ⟨y,fun z => ⟨fun e => ext H fun x => (e x).trans (k x).symm,fun q => q.symm ▸ k⟩⟩

theorem transOfLe {x t : V} (ht : ord t) (l : le x t) : tr x :=
  l.elim (ht.2 _) (fun e => e.symm ▸ ht.1)

theorem reachesLimit (H : ZF V) {θ h W b t j S u : V} (ht : ord t) (hb : b ∈ t)
    (g : graph j (el θ) (fun y => le y t))
    (e : ∀ i y, val j i y ↔ i ∈ θ ∧ combined h W b t i y)
    (k : ∀ n f, val W n f → graph f (el θ) (fun y => le y t))
    (cof : ∀ x, x ∈ t → ∃ n f p, val W n f ∧ sup f S p ∧ b ∈ p ∧ x ∈ p)
    (p : sup j S u) : u = t := by
  refine ext H fun x => ⟨subSup ht g p x,?_⟩
  intro xt
  obtain ⟨n,f,r,nf,s,br,xr⟩ := cof x xt
  have bothMem : ∃ i y, i ∈ S ∧ val f i y ∧ b ∈ y ∧ x ∈ y := by
    rcases comparable H ht xt hb with (l|l)|l
    · obtain ⟨i,y,si,iy,by'⟩ := (s b).mp br
      exact ⟨i,y,si,iy,by',transOfLe ht (typed (k n f nf) iy).2 _ by' _ l⟩
    · subst x; obtain ⟨i,y,si,iy,by'⟩ := (s b).mp br
      exact ⟨i,y,si,iy,by',by'⟩
    · obtain ⟨i,y,si,iy,xy⟩ := (s x).mp xr
      exact ⟨i,y,si,iy,transOfLe ht (typed (k n f nf) iy).2 _ xy _ l,xy⟩
  obtain ⟨i,y,si,iy,by',xy⟩ := bothMem
  obtain ⟨z,iz⟩ := total g (typed (k n f nf) iy).1
  exact (p x).mpr ⟨i,z,si,iz,(((e i z).mp iz).2 x).mpr ⟨xt,.inr ⟨n,f,y,nf,iy,by',xy⟩⟩⟩

theorem successorCaps {J t h j θ C : V}
    (e : ∀ i y, val j i y ↔ i ∈ θ ∧ raise J t h i y)
    (bh : obeysCaps C h) (bs : ∀ k, k ∈ J → obeysCaps C k) : obeysCaps C j := by
  intro T c tc i y ti iy
  rcases ((e i y).mp iy).2 with ⟨⟨k,kJ,ik⟩,eq⟩|⟨_,k⟩
  · subst y; exact bs k kJ T c tc i t ti ik
  · exact bh T c tc i y ti k

theorem limitCaps {θ h W b t j C : V}
    (e : ∀ i y, val j i y ↔ i ∈ θ ∧ combined h W b t i y)
    (bh : obeysCaps C h) (bs : ∀ n f, val W n f → obeysCaps C f) : obeysCaps C j := by
  intro T c tc i y ti iy x xy
  rcases ((((e i y).mp iy).2 x).mp xy).2 with ⟨z,v,xz⟩|⟨n,f,z,nf,v,_,xz⟩
  · exact bh T c tc i z ti v x xz
  · exact bs n f nf T c tc i z ti v x xz

theorem extendOld {θ t j h : V} (g : graph j (el θ) (fun y => le y t))
    (gh : graph h (el θ) (fun y => le y t))
    (keep : ∀ i v y, val h i v → val j i y → sub v y)
    {U s u : V} (old : sup h U s) (cur : sup j U u) : sub s u := by
  intro x hx
  obtain ⟨i,v,iU,iv,xv⟩ := (old x).mp hx
  obtain ⟨y,iy⟩ := total g (typed gh iv).1
  exact (cur x).mpr ⟨i,y,iU,iy,keep i v y iv iy x xv⟩

theorem successorKeeps {θ h J t j : V} (ht : ord t) (g : graph j (el θ) (fun y => le y t))
    (gh : graph h (el θ) (fun y => le y t))
    (e : ∀ i y, val j i y ↔ i ∈ θ ∧ raise J t h i y)
    {U s u : V} (old : sup h U s) (cur : sup j U u) : sub s u := by
  refine extendOld g gh ?_ old cur
  intro i v y iv iy
  rcases ((e i y).mp iy).2 with ⟨_,l⟩|⟨_,l⟩
  · subst y; exact subOfLe ht (typed gh iv).2
  · have eq := unique gh iv l
    subst v
    exact fun _ k => k

theorem limitKeeps {θ h W b t j : V} (ht : ord t) (g : graph j (el θ) (fun y => le y t))
    (gh : graph h (el θ) (fun y => le y t))
    (e : ∀ i y, val j i y ↔ i ∈ θ ∧ combined h W b t i y)
    {U s u : V} (old : sup h U s) (cur : sup j U u) : sub s u := by
  refine extendOld g gh ?_ old cur
  intro i v y iv iy x xv
  exact (((e i y).mp iy).2 x).mpr ⟨subOfLe ht (typed gh iv).2 x xv,.inl ⟨v,iv,xv⟩⟩
end IU4103
