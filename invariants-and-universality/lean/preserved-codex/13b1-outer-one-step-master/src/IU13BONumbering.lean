import IU13BOBound

/-! An internal sequence onto the node set and a single internal real
for the strict-extension diagram on the numerical indices. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {a : Assignment} {e : Search.Enum} {v : ℕ → Second} {T Y : Z} {k : ℕ} {s : Stem}

namespace Syntax
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def indexed : Formula :=
  (fun (N T A p : Tm) => Eb N fun i => Eb T fun z =>
    both (equal p (op i z)) (Ab T fun u => implies (member (op i u) A) (equal z u)))
    (bound 0) (bound 1) (bound 2) (bound 3) 4

def links : Formula :=
  (fun (N L R A D i : Tm) => Eb N fun j => Eb N fun k => exm fun b => exm fun c =>
    both (member (op i j) L) (both (member (op i k) R)
      (both (member (op j b) A) (both (member (op k c) A) (member (op b c) D)))))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) (bound 5) 6

theorem indexed_ok : indexed.Scoped 4 := by decide
theorem links_ok : links.Scoped 6 := by decide
end Syntax

theorem numbered_tree (sep : Separates g.M) (rep : Replaces g.M) (mt : T ∈ g.M)
    (tr : Tree a e v T) : Enumerated g.M T := by
  obtain ⟨f,mf,eq⟩ := layer_numbered g sep rep 15
  have n := g.U.omega_mem
  have cv : Params g.M [seqCode f,T,omegaSet] :=
    cons (cons (cons (by simp [Params]) n) mt) mf
  have box := (g.B.checkFragment g.P).prod n mt
  have q : DecisionFormula.Separate g.M (prod omegaSet T)
      (fun p => ∃ i ∈ omegaSet, ∃ z ∈ T, p = pair i z ∧
        ∀ u ∈ T, pair i u ∈ seqCode f → z = u) :=
    cut g.P g.B sep _ cv _ Syntax.indexed_ok box
  obtain ⟨D,md,r⟩ := q
  have total (i) : ∃ z ∈ T, pair (digit i) z ∈ D := by
    have choose (z) (m : z ∈ T) (l : ∀ u ∈ T, pair (digit i) u ∈ seqCode f → z = u) :
        pair (digit i) z ∈ D := by
      have h := pair_mem_prod.mpr ⟨mem_omegaSet i,m⟩
      exact (r _ (g.P.down box h)).mpr ⟨h,_,mem_omegaSet i,z,m,rfl,l⟩
    by_cases h : f i ∈ T
    · exact ⟨_,h,choose _ h fun _ _ l => ((seqCode_iff _ _ _).mp l).symm⟩
    · have m := (tr ∅).mpr (.inl rfl)
      refine ⟨_,m,choose _ m fun u hu l => ?_⟩
      exact (h ((seqCode_iff _ _ _).mp l ▸ hu)).elim
  obtain ⟨u,mu,b⟩ := select_mem sep rep mt md total
  have spec (i) : u i ∈ T ∧ ∀ z ∈ T, pair (digit i) z ∈ seqCode f → u i = z := by
    obtain ⟨_,_,_,m,h,k⟩ := ((r _ (g.P.down md (b i))).mp (b i)).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp h
    exact ⟨m,k⟩
  refine ⟨u,mu,ZFSet.ext fun z => ?_⟩
  constructor
  · intro m
    obtain ⟨i,rfl⟩ := mem_range.mp m
    exact (spec i).1
  · intro m
    have h := bounded_words tr m
    rw [← eq] at h
    obtain ⟨i,rfl⟩ := mem_range.mp h
    exact mem_range.mpr ⟨i,(spec i).2 _ m ((seqCode_iff _ _ _).mpr rfl)⟩

def link (u : ℕ → Z) (D : Z) : C :=
  fun i => decide (pair (u i.unpair.1) (u i.unpair.2) ∈ D)

theorem link_at (u : ℕ → Z) (D : Z) (i j : ℕ) :
    link u D (Nat.pair i j) = true ↔ pair (u i) (u j) ∈ D := by
  simp [link]

theorem link_mem (sep : Separates g.M) (rep : Replaces g.M)
    {u : ℕ → Z} {D : Z} (mu : seqCode u ∈ g.M) (md : D ∈ g.M) :
    tape (link u D) ∈ g.M := by
  let L := fun i : ℕ => i.unpair.1
  let R := fun i : ℕ => i.unpair.2
  have ml := machine_mem g sep rep (Primrec.fst.comp Primrec.unpair)
  have mr := machine_mem g sep rep (Primrec.snd.comp Primrec.unpair)
  have n := g.U.omega_mem
  have cv : Params g.M [D,seqCode u,machine R,machine L,omegaSet] :=
    cons (cons (cons (cons (cons (by simp [Params]) n) ml) mr) mu) md
  have q : DecisionFormula.Separate g.M omegaSet
      (fun i => ∃ j ∈ omegaSet, ∃ k ∈ omegaSet, ∃ b ∈ g.M, ∃ c ∈ g.M,
        pair i j ∈ machine L ∧ pair i k ∈ machine R ∧
        pair j b ∈ seqCode u ∧ pair k c ∈ seqCode u ∧ pair b c ∈ D) :=
    cut g.P g.B sep _ cv _ Syntax.links_ok n
  obtain ⟨A,ma,r⟩ := q
  suffices A = tape (link u D) by rwa [← this]
  apply ZFSet.ext
  intro z
  constructor
  · intro m
    obtain ⟨t,j,hj,k,hk,_,_,_,_,x,y,b,c,l⟩ := (r _ (g.P.down ma m)).mp m
    obtain ⟨i,rfl⟩ := mem_range.mp t
    obtain ⟨j,rfl⟩ := mem_range.mp hj
    obtain ⟨k,rfl⟩ := mem_range.mp hk
    obtain rfl := (machine_iff _ _ _).mp x
    obtain rfl := (machine_iff _ _ _).mp y
    obtain rfl := (seqCode_iff _ _ _).mp b
    obtain rfl := (seqCode_iff _ _ _).mp c
    exact (mem_tape _ _).mpr (decide_eq_true l)
  · intro m
    obtain ⟨i,rfl⟩ := mem_range.mp (tape_subset _ m)
    have t : pair (u (L i)) (u (R i)) ∈ D := of_decide_eq_true ((mem_tape _ _).mp m)
    exact (r _ (g.nat i)).mpr ⟨mem_omegaSet i,_,mem_omegaSet (L i),_,mem_omegaSet (R i),
      _,value_mem g.P mu (L i),_,value_mem g.P mu (R i),(machine_iff _ _ _).mpr rfl,
      (machine_iff _ _ _).mpr rfl,(seqCode_iff _ _ _).mpr rfl,(seqCode_iff _ _ _).mpr rfl,t⟩

end IU13B.Outer
