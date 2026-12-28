import IU4101InternalRectangleName
import IU4102AddressLimitRoster
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def FirstReadback (g w x n : V) : Prop :=
  n ∈ w ∧ val g n x ∧ ∀ i : V, i ∈ n → ¬ val g i x

def firstReadbackF (g w x n : Nat) : IU4102.F :=
  both (.mem n w) (both (valF g n x)
    (.all (.imp (.mem 0 (n+1)) (.imp (valF (g+1) 0 (x+1)) .bot))))

theorem firstReadbackS (env : Nat → V) (g w x n : Nat) :
    sat (firstReadbackF g w x n) env ↔ FirstReadback (env g) (env w) (env x) (env n) := by
  simp only [firstReadbackF,FirstReadback,sat,andS,valS,push]

theorem collapse_selector (H : ZF V) {w A g : V} (hw : omega w) (gm : maps g w A)
    (onto : ∀ x : V, x ∈ A → ∃ n : V, val g n x) :
    ∃ s : V, maps s A w ∧ ∀ x n : V,
      val s x n ↔ x ∈ A ∧ FirstReadback g w x n := by
  apply makeGraph H ⟨A,fun _ => Iff.rfl⟩ (FirstReadback g w)
    (ex (both (pairF 1 2 0) (firstReadbackF 3 4 2 0))) (push g fun _ => w)
    (by intros; simp only [exS,andS,pairS,firstReadbackS,push])
    (fun _ _ _ h => h.1)
  intro x xa
  obtain ⟨J,hJ⟩ := sep H w (fun n => val g n x) (valF 1 0 2)
    (push g fun _ => x)
    (by intros; simp only [valS,push])
  obtain ⟨n,ng⟩ := onto x xa
  obtain ⟨j,hj,least⟩ := H.2.1 J (fun e =>
    e n ((hJ n).mpr ⟨(typed gm ng).1,ng⟩))
  obtain ⟨jw,jv⟩ := (hJ j).mp hj
  have ow := omegaOrd H hw
  have first : FirstReadback g w x j :=
    ⟨jw,jv,fun k kj kv => least k kj ((hJ k).mpr ⟨((omegaOrd H hw).1 j jw k kj),kv⟩)⟩
  refine ⟨j,fun z => ⟨fun zh => ?_,fun e => e.symm ▸ first⟩⟩
  rcases compareOrd H (ordMember ow zh.1) (ordMember ow jw) with (h|h)|h
  · exact (first.2.2 z h zh.2.1).elim
  · exact h
  · exact (zh.2.2 j h jv).elim

theorem natural_path (H : ZF V) {w A g s b : V} (gm : maps g w A) (sm : maps s A w)
    (read : ∀ x n : V, val s x n → val g n x) (bm : maps b w A) :
    ∃ p : V, maps p w w ∧ ∀ i x : V, val b i x ↔
      ∃ n : V, val p i n ∧ val g n x := by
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
  refine ⟨p,pm,fun i x => ?_⟩
  constructor
  · intro bx
    obtain ⟨n,ns⟩ := total sm (typed bm bx).2
    exact ⟨n,(ev i n).mpr ⟨(typed bm bx).1,x,bx,ns⟩,read x n ns⟩
  · rintro ⟨n,pn,nx⟩
    obtain ⟨_,y,by',yn⟩ := (ev i n).mp pn
    have equ := unique gm (read y n yn) nx
    exact equ ▸ by'


theorem actual_prefix_reparameterization {w g b p n t : V}
    (track : ∀ i x : V, val b i x ↔ ∃ k : V, val p i k ∧ val g k x)
    (tp : IU4102.Native.PhysicalPrefix w p n t) :
    ∃ l : V, succ n l ∧ ∀ i x : V, i ∈ l → (val b i x ↔
      ∃ k : V, val t i k ∧ val g k x) := by
  obtain ⟨l,_lw,sl,pt⟩ := tp
  exact ⟨l,sl,fun i x il => (track i x).trans (exists_congr fun k =>
    and_congr_left fun _ => ⟨fun h => (valPast pt).mpr ⟨il,h⟩,
      fun h => ((valPast pt).mp h).2⟩)⟩

end IU4101InternalCollapse
