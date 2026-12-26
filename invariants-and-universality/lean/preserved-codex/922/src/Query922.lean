import Branch922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


namespace RealTests
open JPCube.Effective (Ar Fn RealVar)
open Computable
open IU923 (tape_fn tape_surj)
open Encodable (encode)
open TypicalConstantSelection (decodeD decodeD_encode pr_decodeD)

noncomputable section

open IU923.Support (query agrees_encode accept closed_accept light_query)
open IU923 (natTag pairB)

variable {G : X → X → Prop} {T : Set X → Prop}

def search (x y : X) := (zip (left ∘ x) y,right (x 0))

theorem read_search {P : X × ℕ → Prop} (h : IU923.proj (natTag id) P) :
    an (fun x y => P (search x y)) := by
  obtain ⟨t,ht⟩ := h
  let f := fun z => natTag id (search (left ∘ z) (right ∘ z))
  have c : Fn (fun r => f (data r)) := by
    have y := (tape_fn 0).map pl.to_comp
    exact pair_fn (pair_fn (y.map pl.to_comp) ((tape_fn 0).map pr.to_comp))
      ((y.sub (const 0)).map pr.to_comp)
  have g : Ar (fun r (_ : ℕ) => ∀ n, IU923.run t
      (pair (IU923.pre (f (data r)) n) (IU923.pre (IU923.tape 1 r) n)) = 0) :=
    Ar.all (((pair_fn ((IU923.word_fn c).map Computable.encode)
      ((IU923.word_fn (tape_fn 1)).map Computable.encode)).map
        (Primrec.nat_iff.mpr t.run_nat_primrec).to_comp).eq (.lift (const 0)) |>.sub snd)
  apply A.iso
  exact (A.tape (f := fun z w (_ : ℕ) => ∀ n, IU923.run t
    (pair (IU923.pre (f z) n) (IU923.pre w n)) = 0) g).iff fun _ _ => (ht _).symm

def nodeSet (G : X → X → Prop) (x : X) (s : S) :=
  {y : X | query G (zip x y,encode s)}

theorem node_dual (ht : Quantifier T)
    (hg : IU923.proj (fun p : X × X => pairB p.1 p.2) (fun p => G p.1 p.2))
    (hu : ∀ y, ∃! w, G y w) : Dual (fun x s => T (nodeSet G x s)) := by
  obtain ⟨hp,hn⟩ := light_query hg hu
  obtain ⟨a,b⟩ := ht (fun x y => query G (search x y)) ⟨read_search hp,read_search hn⟩
  constructor
  · exact (A.wrap a (α := S)).iff fun x i => by
      simp only [nodeSet,search,wrap,zip,probe,left,right,Function.comp_def,unpair_pair]
  exact (A.wrap b (α := S)).iff fun x i => by
    simp only [nodeSet,search,wrap,zip,probe,left,right,Function.comp_def,unpair_pair]

theorem node_iff {x y : X} {s : S} :
    y ∈ nodeSet G x s ↔ ∃ w, G (zip x y) w ∧ w 0 = 1 ∧
      pref (pairB (zip x y) w) s.length = s := by
  refine exists_congr fun w => and_congr Iff.rfl (agrees_encode.trans (and_congr Iff.rfl ?_))
  constructor
  · intro h
    apply List.ext_getElem (len _ _)
    intro i _ hi
    simpa [pref,hi] using h i hi
  intro e i hi
  have h := congrArg (fun u : S => u.getD i 0) e
  rw [get _ hi] at h
  simpa only [List.getD_eq_getElem?_getD] using h

theorem node_children (G : X → X → Prop) (x : X) (s : S) :
    nodeSet G x s ⊆ ⋃ i, nodeSet G x (s ++ [i]) := by
  intro y hy
  obtain ⟨w,h,d,e⟩ := node_iff.mp hy
  refine Set.mem_iUnion.mpr ⟨pairB (zip x y) w s.length,node_iff.mpr ⟨w,h,d,?_⟩⟩
  simpa only [List.length_append,List.length_singleton,pref,List.range_succ,
    List.map_append,List.map_cons,List.map_nil] using
    congrArg (fun u => u ++ [pairB (zip x y) w s.length]) e

theorem node_path (hc : IsClosed {p : X × X | G p.1 p.2}) {x z : X}
    (h : ∀ n, (nodeSet G x (pref z n)).Nonempty) :
    z ∈ accept G ∧ left ∘ left ∘ z = x := by
  have g (n) : ∃ p ∈ accept G, left ∘ left ∘ p = x ∧ pref p n = pref z n := by
    obtain ⟨y,hy⟩ := h n
    obtain ⟨w,k,d,e⟩ := node_iff.mp hy
    rw [len] at e
    refine ⟨pairB (zip x y) w,?_,?_,e⟩
    · change G (IU923.run .fst ∘ pairB _ _) (IU923.run .snd ∘ pairB _ _) ∧
        (IU923.run .snd ∘ pairB (zip x y) w) 0 = 1
      rw [IU923.fst_pairB,IU923.snd_pairB]
      exact ⟨k,d⟩
    funext i; simp [left,pairB,zip]
  constructor
  · rw [← (closed_accept hc).closure_eq]
    refine mem_closure_iff.mpr fun U ho hu => ?_
    obtain ⟨n,f⟩ := TypicalConstantSelection.patch (ho.mem_nhds hu)
    obtain ⟨p,l,_,e⟩ := g n
    exact ⟨p,f (PiNat.mem_cylinder_iff.mpr (TypicalConstantSelection.pref_eq.mp e)),l⟩
  funext i
  obtain ⟨p,_,l,e⟩ := g (i+1)
  rw [Function.comp_apply,Function.comp_apply,← TypicalConstantSelection.pref_eq.mp e i
    (Nat.lt_succ_self _)]
  exact congrFun l i

end
end RealTests
end IU922
