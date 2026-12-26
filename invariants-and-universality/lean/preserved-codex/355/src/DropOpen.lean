import DropAdvance
import IUGregoryActualCanonicalThreeColumnWordBank

open Function Set Filter Topology
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryCollapse
open scoped Classical
namespace IU355
open Key
variable {U : ℕ → Set X} (B : ActualThreeColumnBank U)

def val (x : X) (a : Key) := B.point (payload x a).1 (payload x a).2

theorem val_cont (a : Key) : Continuous (fun x => val B x a) := by
  cases a with
  | row i k => exact (B.continuous_slice k).comp ((tag_cont true).comp (continuous_apply i))
  | _ => simp only [val,payload]; exact continuous_const

def Reads (x : X) (p : Word) (z : X) :=
  ∀ i (h : i < p.length), z i = val B x p[i]

def Hit (x : X) (n : ℕ) (p : Word) := ∀ z, Reads B x p z → z ∈ U n

theorem hit_near {x n p} (o : IsOpen (U n)) (h : Hit B x n p) :
    ∀ᶠ y in 𝓝 x, Hit B y n p := by
  let join (w : X × X) :=
    actualArrayPrefixJoin p.length ((fun i => val B w.1 (p.get i)),w.2)
  have op : IsOpen (join ⁻¹' U n) := o.preimage ((actualArrayPrefixHomeo _).continuous.comp
    ((continuous_pi fun i => (val_cont B (p.get i)).comp continuous_fst).prodMk continuous_snd))
  have sub : ({x} : Set X) ×ˢ (univ : Set X) ⊆ join ⁻¹' U n := by
    rintro ⟨y,z⟩ ⟨(rfl : y = x),_⟩
    apply h
    intro i hi
    exact dite_eq_left hi
  obtain ⟨V,W,hV,_,hx,hw,inc⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ op sub
  filter_upwards [hV.mem_nhds (hx rfl)] with y hy
  intro z hz
  let t : X := fun i => z (p.length+i)
  have e : join (y,t) = z := by
    funext i
    by_cases a : i < p.length
    · simp only [join,actualArrayPrefixJoin,dite_eq_left a]
      exact (hz i a).symm
    · simp only [join,actualArrayPrefixJoin,dite_eq_right a,t,Nat.add_sub_of_le (not_lt.mp a)]
  exact e ▸ (show join (y,t) ∈ U n from inc (show (y,t) ∈ V ×ˢ W from ⟨hy,hw trivial⟩))

theorem fill {n x p} (g : Good x n p) (m : ℕ) (V : Fin m → Set C)
    (op : ∀ i, IsOpen (V i) ∧ (V i).Nonempty) :
    ∃ q, p <+: q ∧ Good x n q ∧
      ∀ z, Reads B x q z → ∀ i : Fin m, z (p.length+i.val) ∈ V i := by
  induction m generalizing p with
  | zero => exact ⟨p,List.prefix_rfl,g,fun _ _ i => Fin.elim0 i⟩
  | succ m ih =>
    let w : C := tag false (fun _ => false)
    obtain ⟨_,hv,⟨k,_,(rfl : _ = w),rfl⟩,out⟩ := B.abundant {w} (singleton_nonempty w)
      _ (op 0).1 (op 0).2 _ (List.finite_toSet (p.map (val B x)))
    have fresh : dot k ∉ p := fun h => out (List.mem_map.mpr ⟨_,h,rfl⟩)
    let r := p ++ [dot k]
    obtain ⟨q,e,hq,hv'⟩ := ih (g.add (a := dot k) trivial fresh)
      (fun i => V i.succ) (fun i => op _)
    refine ⟨q,(List.prefix_append _ _).trans e,hq,?_⟩
    intro z hz i
    refine Fin.cases ?_ (fun j => ?_) i
    · have lt : p.length < r.length := by simp [r]
      have a : r[p.length] = dot k := by simp [r]
      have t := hz p.length (lt.trans_le e.length_le)
      rw [← e.getElem lt,a] at t
      change z p.length ∈ V 0
      rw [t]
      exact hv
    · have t := hv' z hz j
      simpa only [r,List.length_append,List.length_singleton,Fin.val_succ,
        Nat.add_assoc,Nat.add_comm 1] using t

theorem enter {n x p} (g : Good x (n+1) p) :
    ∃ q, p <+: q ∧ Good x (n+1) q ∧ Hit B x n q := by
  let c : CollapseCondition C :=
    ⟨p.length,fun i => val B x (p.get i),by
      intro i j e
      exact g.nd.injective_get (g.inj (List.get_mem _ _) (List.get_mem _ _) (B.independent e))⟩
  have h := B.good n c (fun i => ⟨_,_,rfl⟩)
  obtain ⟨z,hz⟩ := h.2.nonempty
  obtain ⟨m,V,op,inside⟩ := actual_array_open_prefix_box _ h.1 hz
  obtain ⟨q,e,hq,ok⟩ := fill B g m V (fun i => ⟨(op i).1,_,(op i).2⟩)
  refine ⟨q,e,hq,fun y hy => ?_⟩
  have read : actualPrefixRead c y := by
    intro i
    exact (hy i.val (i.isLt.trans_le e.length_le)).trans (congrArg (val B x) (e.getElem i.isLt).symm)
  have mem := inside (fun i => y (c.width+i)) (ok y hy)
  change actualArrayPrefixJoin c.width (c.read,fun i => y (c.width+i)) ∈ U n at mem
  rwa [actualPrefixRead_as_join c y read] at mem

end IU355
