module

public import DJKFiniteRows

@[expose] public section

open Set Function MeasureTheory

namespace InvariantsUniversality.DJK

/-- Hjorth's finite class records. Instead of a list of successor indices,
the second component records its incidence matrix. On actual class records
these carry the same information. Index links go from level n to n+1. -/
abbrev Packet := List (List Bool) × List (List Bool)

def labelWord {X : Type*} (ell : X → Cantor) (n : ℕ) (x : X) : List Bool :=
  List.ofFn (fun k : Fin n => ell x k.val)

def links {X : Type*} [DecidableEq X] (vs ws : List X) : List (List Bool) :=
  vs.map (fun v => ws.map (fun w => decide (v=w)))

def packet {X : Type*} [MeasurableSpace X] [DecidableEq X] {F : ℕ → Setoid X}
    (d : ∀ n, PresentedRows (F n)) (ell : X → Cantor) (n : ℕ) (x : X) : Packet :=
  ((d n).row x |>.map (labelWord ell n),links ((d n).row x) ((d (n+1)).row x))

theorem packet_same {X : Type*} [MeasurableSpace X] [DecidableEq X] {F : ℕ → Setoid X}
    (d : ∀ n, PresentedRows (F n)) (ell : X → Cantor) (hF : Monotone F)
    {n : ℕ} {x y : X} (hxy : F n x y) : packet d ell n x = packet d ell n y := by
  unfold packet
  have h₁ : (d n).row x = (d n).row y := (d n).row_invariant _ _ hxy
  have h₂ : (d (n+1)).row x = (d (n+1)).row y := (d (n+1)).row_invariant _ _ (hF (Nat.le_succ n) hxy)
  rw [h₁,h₂]

theorem labelled_at {X : Type*} {ell : X → Cantor} {n : ℕ} {a b : List X} {i : ℕ} {u v : X}
    (hu : a[i]? = some u) (hv : b[i]? = some v)
    (he : a.map (labelWord ell n) = b.map (labelWord ell n)) :
    ∀ k < n, ell u k = ell v k := by
  have hh := congrArg (fun l : List (List Bool) => l[i]?) he
  rw [List.getElem?_map,List.getElem?_map,hu,hv,Option.map_some,Option.map_some] at hh
  intro k hk
  exact congrFun (List.ofFn_injective (Option.some.inj hh)) ⟨k,hk⟩

theorem linked_forward {X : Type*} [DecidableEq X] {a b c d : List X} {i j : ℕ} {u v : X}
    (hu : a[i]? = some u) (hv : c[i]? = some v) (hnext : b[j]? = some u)
    (he : links a b = links c d) : d[j]? = some v := by
  have hh := congrArg (fun l : List (List Bool) => l[i]?.bind (fun t => t[j]?)) he
  simp only [links,List.getElem?_map,hu,hv,Option.map_some] at hh
  change (b.map fun w => decide (u=w))[j]? = (d.map fun w => decide (v=w))[j]? at hh
  rw [List.getElem?_map,List.getElem?_map,hnext,Option.map_some,decide_eq_true rfl] at hh
  cases hx : d[j]? with
  | none => rw [hx] at hh; cases hh
  | some u' =>
    have hvu : v = u' := of_decide_eq_true (by rw [hx,Option.map_some] at hh; exact (Option.some.inj hh).symm)
    simp only [hvu]

theorem packet_reflects_from {X : Type*} [MeasurableSpace X] [DecidableEq X] {F : ℕ → Setoid X}
    (d : ∀ n, PresentedRows (F n)) (ell : X → Cantor) (hi : Injective ell)
    {N : ℕ} {x y : X}
    (h : ∀ n ≥ N, packet d ell n x = packet d ell n y) : F N x y := by
  obtain ⟨i,hx⟩ := List.mem_iff_getElem?.mp ((d N).mem_row x x |>.mpr ((F N).refl x))
  have hlen : ((d N).row x).length = ((d N).row y).length := by
    simpa only [packet,List.length_map] using congrArg (fun p : Packet => p.1.length) (h N le_rfl)
  obtain ⟨hm,_⟩ := List.getElem?_eq_some_iff.mp hx
  have hm' : i < ((d N).row y).length := hlen ▸ hm
  let y' := ((d N).row y)[i]
  have hy : ((d N).row y)[i]? = some y' := List.getElem?_eq_getElem hm'
  have hy' : F N y y' := (d N).mem_row y y' |>.mp (List.mem_iff_getElem?.mpr ⟨i,hy⟩)
  have hTrack (n : ℕ) (hn : N ≤ n) :
      ∃ j : ℕ, ((d n).row x)[j]? = some x ∧ ((d n).row y)[j]? = some y' := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨i,hx,hy⟩
    | succ n hn ih =>
      obtain ⟨j,hjx,hjy⟩ := ih
      obtain ⟨k,hkx⟩ := List.mem_iff_getElem?.mp
        ((d (n+1)).mem_row x x |>.mpr ((F (n+1)).refl x))
      have hl := congrArg Prod.snd (h n hn)
      exact ⟨k,hkx,linked_forward hjx hjy hkx hl⟩
  have hxy' : x = y' := hi (funext fun k => by
    let n := max N (k+1)
    obtain ⟨j,hjx,hjy⟩ := hTrack n (le_max_left _ _)
    have hl := congrArg Prod.fst (h n (le_max_left _ _))
    exact labelled_at hjx hjy hl k ((Nat.lt_succ_self k).trans_le (le_max_right _ _)))
  exact (F N).symm (show F N y x by simpa only [hxy'] using hy')

/-- A countable decomposition along measurable index-list tests suffices;
no ambient measurable structure on List X and no choice of invariant raw
enumerators is assumed. -/
theorem measurable_packet_code {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [DecidableEq X] {F : ℕ → Setoid X} (d : ∀ n, PresentedRows (F n))
    (ell : X → Cantor) (hEll : Measurable ell) (c : Packet → ℕ) (n : ℕ) :
    Measurable (fun x => c (packet d ell n x)) := by
  let lookup (a b : List ℕ) (x : X) : ℕ :=
    c ((a.map fun j => labelWord ell n ((d n).enumerate j x)),
      links (a.map fun j => (d n).enumerate j x) (b.map fun j => (d (n+1)).enumerate j x))
  have hm (a b : List ℕ) : Measurable (lookup a b) := by
    let A := Fin a.length → Fin n → Bool
    let B := Fin a.length → Fin b.length → Bool
    let v (x : X) (i : Fin a.length) (j : Fin n) := ell ((d n).enumerate a[i.val] x) j.val
    let w (x : X) (i : Fin a.length) (j : Fin b.length) :=
      decide ((d n).enumerate a[i.val] x = (d (n+1)).enumerate b[j.val] x)
    have hv : Measurable v := measurable_pi_iff.mpr fun i =>
      measurable_pi_iff.mpr fun j =>
        (measurable_pi_apply j.val).comp (hEll.comp ((d n).measurable_enum _))
    have hw : Measurable w := measurable_pi_iff.mpr fun i =>
      measurable_pi_iff.mpr fun j => by
        have hb : MeasurableSet {x | (d n).enumerate a[i.val] x = (d (n+1)).enumerate b[j.val] x} :=
          measurableSet_eq_fun ((d n).measurable_enum _) ((d (n+1)).measurable_enum _)
        have he : (fun x => w x i j) =
            (fun x => if (d n).enumerate a[i.val] x = (d (n+1)).enumerate b[j.val] x then true else false) := by
          funext x
          by_cases h : (d n).enumerate a[i.val] x = (d (n+1)).enumerate b[j.val] x <;> simp [w,h]
        rw [he]
        exact Measurable.ite hb measurable_const measurable_const
    let out (p : A × B) : ℕ :=
      c (List.ofFn (fun i => List.ofFn (p.1 i)), List.ofFn (fun i => List.ofFn (p.2 i)))
    have he (x : X) : out (v x,w x) = lookup a b x := by
      unfold out lookup
      apply congrArg c
      apply Prod.ext
      · exact (List.map_ofFn (f := fun i : Fin a.length => a[i.val])
            (g := fun j => labelWord ell n ((d n).enumerate j x))).symm.trans
          (congrArg (List.map (fun j => labelWord ell n ((d n).enumerate j x))) List.ofFn_getElem)
      · simp only [links,List.map_map]
        have hB (i : Fin a.length) :
            List.ofFn (w x i) = b.map (fun j =>
              decide ((d n).enumerate a[i.val] x = (d (n+1)).enumerate j x)) :=
          (List.map_ofFn (f := fun j : Fin b.length => b[j.val]) (g := fun j =>
            decide ((d n).enumerate a[i.val] x = (d (n+1)).enumerate j x))).symm.trans
           (congrArg (List.map _) List.ofFn_getElem)
        calc
          _ = List.ofFn (fun i : Fin a.length => b.map (fun j =>
              decide ((d n).enumerate a[i.val] x = (d (n+1)).enumerate j x))) :=
            congrArg List.ofFn (funext hB)
          _ = _ := (List.map_ofFn (f := fun i : Fin a.length => a[i.val])
            (g := fun i => b.map (fun j =>
              decide ((d n).enumerate i x = (d (n+1)).enumerate j x)))).symm.trans
            (congrArg (List.map _) List.ofFn_getElem)
    have hEq : lookup a b = out ∘ fun x => (v x,w x) := funext (fun x => (he x).symm)
    rw [hEq]
    exact (measurable_of_countable out).comp (hv.prodMk hw)
  refine measurable_to_countable' fun j => ?_
  have hpart (a : List ℕ × List ℕ) : MeasurableSet
      ({x | (d n).indexList x = a.1} ∩ {x | (d (n+1)).indexList x = a.2} ∩
        {x | lookup a.1 a.2 x = j}) :=
    (((d n).measurable_indexList _).inter ((d (n+1)).measurable_indexList _)).inter
      (hm a.1 a.2 (measurableSet_singleton j))
  rw [show ((fun x => c (packet d ell n x)) ⁻¹' {j}) =
      ⋃ a : List ℕ × List ℕ, {x | (d n).indexList x = a.1} ∩ {x | (d (n+1)).indexList x = a.2} ∩
        {x | lookup a.1 a.2 x = j} by
    ext x
    constructor
    · intro hx
      change c (packet d ell n x) = j at hx
      refine mem_iUnion.mpr ⟨⟨(d n).indexList x,(d (n+1)).indexList x⟩,⟨⟨rfl,rfl⟩,?_⟩⟩
      change lookup ((d n).indexList x) ((d (n+1)).indexList x) x = j
      simpa only [lookup,packet,PresentedRows.row,List.map_map,Function.comp_def] using hx
    · intro hx
      obtain ⟨⟨a,b⟩,⟨ha,hb⟩,hh⟩ := mem_iUnion.mp hx
      change (d n).indexList x = a at ha
      change (d (n+1)).indexList x = b at hb
      change lookup a b x = j at hh
      change c (packet d ell n x) = j
      simpa only [lookup,← ha,← hb,packet,PresentedRows.row,List.map_map,Function.comp_def] using hh]
  exact MeasurableSet.iUnion hpart

end InvariantsUniversality.DJK
end
