import Law922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open Set Filter
open IU923 (cyl prefixProjection)
open IU923.Category (core core_local core_exception proj_child mem_cyl_iff)
open JPCube.Effective (Ar Fn RealVar)

def supports (T : S → S → Prop) := {y : X | ∃ z : X, ∀ n, T (pref y n) (pref z n)}

def denseList (L : S → Prop) := ∀ v : S, ∃ w, v <+: w ∧ L w

def scheme (T L : S → S → Prop) :=
  denseList (L []) ∧ ∀ s u, L s u →
    (s.length ≤ u.length ∧ T (u.take s.length) s) ∧
    ∀ v, u <+: v → ∃ i w, v <+: w ∧ L (s ++ [i]) w

theorem occupied (s : S) : (cyl s).Nonempty := by
  refine ⟨fun i => s.getD i 0,fun i => ?_⟩
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem cyl_clopen (s : S) : IsClopen (cyl s) := by
  have e : cyl s = ⋂ i : Fin s.length, {x : X | x i = s.get i} :=
    Set.ofPred_forall (fun (i : Fin s.length) (x : X) => x i = s.get i)
  rw [e]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete {s.get i}).preimage (continuous_apply _)

theorem shrink {u v : S} (h : u <+: v) : cyl v ⊆ cyl u := by
  rw [cyl_eq,cyl_eq]
  intro y hy
  change pref y v.length = v at hy
  exact (take y h.length_le).symm.trans ((congrArg (List.take u.length) hy).trans
    (List.prefix_iff_eq_take.mp h).symm)

theorem patch {V : Set X} (h : IsOpen V) {x : X} (hx : x ∈ V) {u : S}
    (hu : x ∈ cyl u) (n : ℕ) : ∃ v, u <+: v ∧ n ≤ v.length ∧ cyl v ⊆ V := by
  obtain ⟨k,hk⟩ := TypicalConstantSelection.patch (h.mem_nhds hx)
  let l := max k (max u.length n)
  have a : u.length ≤ l := le_max_of_le_right (le_max_left _ _)
  have b : n ≤ l := le_max_of_le_right (le_max_right _ _)
  rw [cyl_eq] at hu
  refine ⟨pref x l,List.prefix_iff_eq_take.mpr ((show pref x u.length = u from hu).symm.trans
    (take x a).symm),by rwa [len],?_⟩
  apply Subset.trans _ hk
  rw [cyl_eq,len]
  intro y hy
  exact PiNat.mem_cylinder_iff.mpr fun i hi => TypicalConstantSelection.pref_eq.mp
    (show pref y l = pref x l from hy) i (hi.trans_le (le_max_left _ _))

theorem residual_scheme {T : S → S → Prop} (h : supports T ∈ residual X) :
    ∃ L, scheme T L := by
  let R : Set (X × X) := {p | ∀ n, T (pref p.1 n) (pref p.2 n)}
  let A := prefixProjection R
  let L := fun s u : S => s.length ≤ u.length ∧ cyl u ⊆ core (A s)
  have put (s v : S) {x : X} (hx : x ∈ cyl v) (hc : x ∈ core (A s)) :
      ∃ w, v <+: w ∧ L s w := patch isOpen_interior hc hx _
  refine ⟨L,?_,?_⟩
  · intro v
    have e : A [] = supports T := by
      ext x
      exact ⟨fun ⟨w,_,hw⟩ => ⟨w,hw⟩,fun ⟨w,hw⟩ => ⟨w,mem_cyl_iff.mpr rfl,hw⟩⟩
    have g : IsMeagre (A [])ᶜ := by rw [IsMeagre,compl_compl,e]; exact h
    by_contra hn
    apply not_isMeagre_of_isOpen (cyl_clopen v).2 (occupied v)
    apply (g.union (core_exception (A []))).mono
    intro x hx
    by_cases a : x ∈ A []
    · exact .inr ⟨a,fun hc => hn (put [] v hx hc)⟩
    exact .inl a
  rintro s u ⟨l,hc⟩
  constructor
  · obtain ⟨y,hy⟩ := occupied u
    obtain ⟨x,hx,z,hz,hR⟩ := nonempty_of_not_isMeagre (core_local (hc hy) (cyl_clopen u).2 hy)
    have a := hR s.length
    rw [cyl_eq] at hx hz
    refine ⟨l,?_⟩
    rw [← show pref x u.length = u from hx,take x l]
    rwa [show pref z s.length = s from hz] at a
  intro v hv
  obtain ⟨x,hx⟩ := occupied v
  by_contra hn
  apply core_local (hc (shrink hv hx)) (cyl_clopen v).2 hx
  apply (isMeagre_iUnion fun i => core_exception (A (s ++ [i]))).mono
  rintro y ⟨hy,ha⟩
  obtain ⟨i,hi⟩ := proj_child R s ha
  exact mem_iUnion.mpr ⟨i,hi,fun g => hn ⟨i,put _ v hy g⟩⟩

def opened (L : S → S → Prop) (s : S) := {y : X | ∃ u, L s u ∧ y ∈ cyl u}

theorem opened_open (L : S → S → Prop) (s : S) : IsOpen (opened L s) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨u,g,h⟩
  exact ⟨cyl u,fun _ f => ⟨u,g,f⟩,(cyl_clopen u).2,h⟩

theorem residual_dense {U : Set X} (h : IsOpen U)
    (g : ∀ v, ∃ w, v <+: w ∧ cyl w ⊆ U) : U ∈ residual X := by
  apply residual_of_dense_open h
  apply dense_iff_inter_open.mpr
  rintro V ho ⟨x,hx⟩
  obtain ⟨v,_,_,hv⟩ := patch ho hx (u := []) (mem_cyl_iff.mpr rfl) 0
  obtain ⟨w,e,hU⟩ := g v
  obtain ⟨y,hy⟩ := occupied w
  exact ⟨y,hv (shrink e hy),hU hy⟩

theorem scheme_residual {T L : S → S → Prop} (h : scheme T L) : supports T ∈ residual X := by
  have start : opened L [] ∈ residual X := by
    apply residual_dense (opened_open L [])
    intro v
    obtain ⟨w,e,hg⟩ := h.1 v
    exact ⟨w,e,fun _ hw => ⟨w,hg,hw⟩⟩
  have ext : ∀ᶠ x in residual X, ∀ s, x ∈ opened L s → ∃ i, x ∈ opened L (s ++ [i]) := by
    apply eventually_countable_forall.mpr
    intro s
    let D := ⋃ i : ℕ, opened L (s ++ [i])
    have g : ∀ᶠ x in residual X, ∀ u, L s u → x ∈ cyl u → x ∈ D := by
      apply eventually_countable_forall.mpr
      intro u
      by_cases e : L s u
      · have m : (cyl u)ᶜ ∪ D ∈ residual X := by
          apply residual_dense ((cyl_clopen u).1.isOpen_compl.union (isOpen_iUnion fun i =>
            opened_open _ _))
          intro v
          by_cases a : (cyl u ∩ cyl v).Nonempty
          · obtain ⟨x,hx,hy⟩ := a
            obtain ⟨b,hb,l,hs⟩ := patch (cyl_clopen v).2 hy hx v.length
            have f : v <+: b := by
              obtain ⟨y,gy⟩ := occupied b
              have p := hs gy
              rw [cyl_eq] at p gy
              exact List.prefix_iff_eq_take.mpr ((show pref y v.length = v from p).symm.trans
                ((take y l).symm.trans (congrArg (List.take v.length) gy)))
            obtain ⟨i,w,ew,hw⟩ := (h.2 s u e).2 b hb
            exact ⟨w,f.trans ew,fun _ z => .inr (mem_iUnion.mpr ⟨i,w,hw,z⟩)⟩
          exact ⟨v,List.prefix_refl _,fun y hy => .inl fun hx => a ⟨y,hx,hy⟩⟩
        exact mem_of_superset m fun _ hx _ hy => hx.resolve_left fun f => f hy
      exact Eventually.of_forall fun _ e' => (e e').elim
    exact g.mono fun _ a ⟨u,e,z⟩ => mem_iUnion.mp (a u e z)
  refine mem_of_superset (inter_mem start ext) ?_
  rintro x ⟨hx,g⟩
  obtain ⟨w,hw⟩ := IU923.Category.branch (U := opened L) hx g
  refine ⟨w,fun n => ?_⟩
  obtain ⟨u,he,hu⟩ := hw n
  obtain ⟨l,a⟩ := (h.2 _ _ he).1
  rw [cyl_eq] at hu
  simp only [IU923.Category.initial,List.length_ofFn] at l a
  rw [← show pref x u.length = u from hu,take x l] at a
  simpa only [pref_word] using a

open IU923.CategoryCode (zipped zipped_prim)
open IU923 (natTag)
open Encodable (encode)

def side (t : Bool) (v : X) (u s : S) :=
  rootCheck (spool (pair (right (v 0)) t.toNat)
    (zipped (bits (pref v s.length),u)) s) = true

def vertical := side false

theorem side_eq {e : ℕ} (he : Valid e) (x : X) (t : Bool) :
    supports (side t (natTag id (x,e))) = {y | (array x,y) ∈ field e ↔ t = true} := by
  apply Set.ext
  intro y
  have a : proj (natTag id (x,e)) = array x := by
    funext r k
    simp [proj,array,natTag,IU923.pairB]
  have b : right (natTag id (x,e) 0) = e := by simp [natTag,IU923.pairB,right]
  have g (n : ℕ) :
      zipped (TypicalConstantSelection.pref (TypicalConstantSelection.flat (array x)) n,
        pref y n) = pref (prod (array x) y) n := zipped_eq (array x,y) n
  change (∃ z, ∀ n, side t (natTag id (x,e)) (pref y n) (pref z n)) ↔
    (Holds e (prod (array x) y) ↔ t = true)
  rw [polarities he]
  refine exists_congr fun z => ?_
  simp only [side,b,len,bits_pref,a,g,spool_eq]
  exact (root_prefix e (prod (array x) y) t z).symm

theorem support_eq {e : ℕ} (he : Valid e) (x : X) :
    supports (vertical (natTag id (x,e))) = (Prod.mk (array x) ⁻¹' field e)ᶜ := by
  rw [vertical,side_eq he]
  ext y
  simp

def listed (u : X) (s w : S) := u (encode (s,w)) = 1

open Computable in
theorem side_ar (t : Bool) : Ar (fun r (p : S × S) => side t (IU923.tape 0 r) p.1 p.2) := by
  have e : Fn (fun r (_ : S × S) => pair (right (IU923.tape 0 r 0)) t.toNat) :=
    pair_fn (((IU923.tape_fn 0).sub (const 0)).map pr.to_comp) (.lift (const t.toNat))
  have a := ((pref_fn 0).sub (list_length.comp (snd (α := S) (β := S)))).map bits_pr.to_comp
  have b := (a.pair (Fn.lift fst)).map zipped_prim.to_comp
  have c : Primrec (fun p : ℕ × S × S => spool p.1 p.2.1 p.2.2) :=
    spool_pr Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (((e.pair (b.pair (Fn.lift snd))).map c.to_comp).map root_pr.to_comp).eq (.lift (const true))

open Computable in
theorem ar_cert {V : RealVar → S → S → Prop}
    (hv : Ar (fun r (p : S × S) => V r p.1 p.2)) :
    Ar (fun r (_ : ℕ) => scheme (V r) (listed (IU923.tape 1 r))) := by
  have l {α : Type} [Primcodable α] {s u : α → S} (hs : Computable s) (hu : Computable u) :
      Ar (fun r a => listed (IU923.tape 1 r) (s a) (u a)) :=
    ((IU923.tape_fn 1).sub (Computable.encode.comp (hs.pair hu))).eq (.lift (const 1))
  have p {α : Type} [Primcodable α] {s u : α → S} (hs : Computable s) (hu : Computable u) :
      Ar (fun _ a => s a <+: u a) := by
    simp_rw [List.prefix_iff_eq_take]
    exact Ar.eq hs (Primrec.list_take.to_comp.comp (list_length.comp hs) hu)
  unfold scheme denseList
  apply Ar.conj
  · apply Ar.all
    apply Ar.ex
    exact (p (snd.comp fst) snd).conj (l (const []) snd)
  apply Ar.all
  apply Ar.all
  apply (l (snd.comp fst) snd).imp
  apply Ar.conj
  · have c : Computable (fun v : (ℕ × S) × S => (v.2.take v.1.2.length,v.1.2)) :=
      (Primrec.list_take.to_comp.comp (list_length.comp (snd.comp fst)) snd).pair (snd.comp fst)
    apply Ar.conj
    · exact Ar.le (list_length.comp (snd.comp fst)) (list_length.comp snd)
    exact hv.sub c
  apply Ar.all
  apply (p (snd.comp fst) snd).imp
  apply Ar.ex
  apply Ar.ex
  exact (p (snd.comp (fst.comp fst)) snd).conj (l
    (list_append.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))
      (list_cons.comp (snd.comp fst) (const []))) snd)

theorem scheme_ar :
    Ar (fun r (_ : ℕ) => scheme (vertical (IU923.tape 0 r)) (listed (IU923.tape 1 r))) :=
  ar_cert (V := fun r => vertical (IU923.tape 0 r)) (side_ar false)

theorem meagre_proj : IU923.proj (natTag id)
    (fun p : X × ℕ => supports (vertical (natTag id p)) ∈ residual X) := by
  classical
  refine ((IU923.proj_of_ar scheme_ar (IU923.tape_fn 0)).comp (natTag id)).congr (fun p => ?_)
  constructor
  · rintro ⟨r,h,e⟩
    rw [← e]
    exact scheme_residual h
  intro h
  obtain ⟨L,hL⟩ := residual_scheme h
  let d := fun i => if L (TypicalConstantSelection.decodeD (α := S × S) i).1
    (TypicalConstantSelection.decodeD (α := S × S) i).2 then 1 else 0
  have eq : listed d = L := by
    funext s u
    simp only [listed,d,TypicalConstantSelection.decodeD_encode]
    simp
  obtain ⟨r,hr⟩ := IU923.tape_surj (fun i => if i = 0 then natTag id p else d)
  refine ⟨r,?_,hr 0⟩
  simpa only [hr,ite_true,one_ne_zero,ite_false,eq] using
    (show scheme (vertical (natTag id p)) L from hL)

theorem category_code : ∃ t, coIndex {e | Valid e ∧
    ∀ w, ¬ IsMeagre (Prod.mk w ⁻¹' field e)} t := by
  obtain ⟨t,ht,g⟩ := proj_index (IU923.proj.exists_real (c := probe) meagre_proj)
  apply co_of_an
  apply an_eqv (an_or (fails_an invalid_pr) (nat_analytic ⟨t,ht,g⟩))
  intro x _
  have a : fails invalidCheck (x 0) ↔ ¬ Valid (x 0) := by
    rw [valid_lightface]
    simp only [fails,not_forall,not_exists,Bool.not_eq_false]
    rfl
  change (fails invalidCheck (x 0) ∨ ¬¬∃ b, supports (vertical (natTag id (b,x 0))) ∈ residual X) ↔
      ¬(Valid (x 0) ∧ ∀ w, ¬IsMeagre (Prod.mk w ⁻¹' field (x 0)))
  by_cases h : Valid (x 0)
  · simp only [a,h,true_and,not_true_eq_false,false_or,support_eq h,
      not_not,not_forall,IsMeagre]
    exact ⟨fun ⟨v,hv⟩ => ⟨array v,hv⟩,fun ⟨w,hw⟩ =>
      ⟨flat w,by simpa only [array_flat] using hw⟩⟩
  simp [a,h]

theorem meagre_analytic {P : Set (W × X)} (hp : TypicalConstantSelection.LightfaceDelta11 P) :
    analytic {w | IsMeagre (Prod.mk w ⁻¹' P)} := by
  obtain ⟨e,he,g⟩ := array_index hp
  have f : field e = P := Set.ext fun p => g p.1 p.2
  obtain ⟨c,hc⟩ := IU923.PR.of_natPrimrec (Primrec.nat_iff.mp (Primrec.const e))
  have d : IU923.proj id (fun x => supports (vertical (natTag id (x,e))) ∈ residual X) :=
    (meagre_proj.comp (fun x : X => (x,e))).recode (.pair .ident c)
      (by intros; simp [natTag,IU923.pairB,hc])
  obtain ⟨_,ht,a⟩ := IU923.Basis.to_projection
    (S := {x | supports (vertical (natTag id (x,e))) ∈ residual X}) d
  refine ⟨_,ht,fun w => ?_⟩
  have s (x : X) (n : ℕ) : TypicalConstantSelection.pref x n = pref x n := rfl
  simpa only [Set.mem_ofPred_eq,s,support_eq he,array_flat,f,IsMeagre] using a (flat w)

end IU922
