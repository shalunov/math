import Consistent922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open Encodable (encode)
open JPCube.Effective (RealVar Ar)

def Indexed (A : Set ℕ) := ∃ t, coIndex A t

variable {A B : Set ℕ}

theorem Indexed.test (h : Indexed A) : an (fun x _ => x 0 ∉ A) := by
  obtain ⟨t,h,e⟩ := h
  exact nat_analytic ⟨t,h,e⟩

theorem Indexed.meet (h : Indexed A) (g : Indexed B) : Indexed (A ∩ B) :=
  co_of_an (an_eqv (an_or h.test g.test) fun _ _ => not_and_or.symm)

theorem Indexed.join (h : Indexed A) (g : Indexed B) : Indexed (A ∪ B) :=
  co_of_an (an_eqv (an_and h.test g.test) fun _ _ => not_or.symm)

theorem Indexed.pull (h : Indexed A) {f : ℕ → ℕ} (hf : Primrec f) :
    Indexed (f ⁻¹' A) := by
  obtain ⟨t,c,e⟩ := h
  exact ⟨_,pre c ((hf.comp Primrec.fst).pair Primrec.snd),fun i => e (f i)⟩

theorem indexed_of_computable {p : ℕ → Prop} (h : ComputablePred p) : Indexed {i | p i} :=
  ⟨_,pre h.not Primrec.fst,fun _ => by simp⟩

theorem indexed_valid : Indexed {e | Valid e} := by
  apply co_of_an
  apply an_eqv (fails_an invalid_pr)
  intro x _
  simp only [Set.mem_ofPred_eq,valid_lightface,not_forall,not_exists,Bool.not_eq_false,fails]
  rfl

def cutsAt (l : ℕ) (k : K) := Holds l (probe (encode k))

theorem both_cuts {l : ℕ} (h : Valid l) (b : Bool) :
    anNat (fun k => (cutsAt l k ↔ b = true)) := by
  have a : Primrec (fun p : K × S => pref (probe (encode p.1)) p.2.length) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec₂.mk (Primrec.encode.comp (Primrec.fst.comp Primrec.fst)))
  refine ⟨_,(Primrec.eq.comp (root_pr.comp (spool_pr (Primrec.const (pair l b.toNat))
    a Primrec.snd)) (Primrec.const true)).computablePred,fun k => ?_⟩
  simp only [len,spool_eq]
  exact root_analytic h (probe (encode k)) b

theorem eff_iff_index (μ : Measure X) : eff μ ↔ ∃ l, LawIndex l μ := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨l,hl,e⟩ := law_index h
    exact ⟨l,h.1,hl,e⟩
  rintro ⟨l,h,v,c⟩
  exact ⟨h,by simpa [cutsAt,c] using both_cuts v true,
    by simpa [cutsAt,c] using both_cuts v false⟩

def noCut (a : ℕ × K) := ∃ z, Witness a.1 (probe (encode a.2)) false z

theorem noProj : IU923.proj (fun a : ℕ × K => probe (encode a)) noCut :=
  ((taggedEval false).comp (fun a : ℕ × K => (probe (encode a.2),a.1))).recode
    (.pair .snd .fst) (by rintro ⟨l,k⟩ i; simp [IU923.natTag,IU923.pairB,probe,
      Encodable.encode_prod_val])

noncomputable def readCut (O : RealVar → ℕ × K → Prop) (j : ℕ)
    (r : RealVar) (k : K) := O (slice r j) (IU923.tape 0 r 0,k)

theorem readCut_ar {O : RealVar → ℕ × K → Prop} (h : Ar O) (j : ℕ) : Ar (readCut O j) :=
  ((JPCube.Effective.Fn.lift (Computable.const j)).pair
    (((IU923.tape_fn 0).sub (Computable.const 0)).pair
      (JPCube.Effective.Fn.lift Computable.id))).subst (ar_slice h)

theorem supply (l : ℕ) (s t : RealVar) :
    ∃ r, IU923.tape 0 r = probe l ∧ slice r 0 = s ∧ slice r 1 = t := by
  obtain ⟨u,hu⟩ := IU923.tape_surj (fun _ => probe l)
  let a : RealVar := fun j => if j.unpair.1 = 1 then s j.unpair.2 else
    if j.unpair.1 = 2 then t j.unpair.2 else u j
  refine ⟨a,?_,?_,?_⟩
  · refine Eq.trans ?_ (hu 0)
    funext i
    simp [IU923.tape,a,Encodable.encode_prod_val]
  · funext j; simp [a,slice]
  funext j; simp [a,slice]

theorem indexed_law : Indexed {l | ∃ μ, LawIndex l μ} := by
  obtain ⟨O,ho,os,oc⟩ := IU923.oracle_of_proj yesProj
  obtain ⟨D,hd,ds,dc⟩ := IU923.oracle_of_proj noProj
  let check := fun r => (∀ k, readCut O 0 r k ∨ readCut D 1 r k) ∧
    ¬ Cylinder.coherent (readCut O 0 r)
  have c : Ar (fun r (_ : ℕ) => check r) := by
    apply Ar.conj
    · apply Ar.all
      exact ((readCut_ar ho 0).disj (readCut_ar hd 1)).sub Computable.snd
    exact (Cylinder.coherent_ar (readCut_ar ho 0)).neg
  have co : Indexed {l | ¬∃ r, check r ∧ IU923.tape 0 r = probe l} :=
    proj_index ((IU923.proj_of_ar c (IU923.tape_fn 0)).comp probe)
  suffices {l | ∃ μ, LawIndex l μ} = {l | Valid l} ∩
      {l | ¬∃ r, check r ∧ IU923.tape 0 r = probe l} by
    rw [this]
    exact indexed_valid.meet co
  ext l
  constructor
  · rintro ⟨μ,h,v,e⟩
    refine ⟨v,?_⟩
    rintro ⟨r,⟨g,f⟩,a⟩
    apply f
    have z : readCut O 0 r = Brief922.cut μ := by
      funext k
      apply propext
      rw [← e]
      constructor
      · intro b
        unfold readCut at b
        rw [a] at b
        exact (positive v _).mpr (os _ _ b)
      intro b
      refine (g k).resolve_right (fun n => ?_)
      unfold readCut at n
      rw [a] at n
      exact (negative v _).mpr (ds _ _ n) b
    rw [z]
    exact Cylinder.honest μ
  rintro ⟨v,g⟩
  have h : Cylinder.coherent (cutsAt l) := by
    obtain ⟨s,_,hs⟩ := oc id
    obtain ⟨t,_,ht⟩ := dc id
    obtain ⟨r,a,b,d⟩ := supply l s t
    have eq : readCut O 0 r = cutsAt l := by
      funext k
      apply propext
      unfold readCut
      rw [a,b]
      exact ⟨fun h => (positive v _).mpr (os _ _ h),fun h => hs _ ((positive v _).mp h)⟩
    by_contra f
    refine g ⟨r,⟨fun k => ?_,by rwa [eq]⟩,a⟩
    rw [eq]
    by_cases y : cutsAt l k
    · exact .inl y
    right
    unfold readCut
    rw [a,d]
    exact ht _ ((negative v _).mp y)
  obtain ⟨μ,hμ,hcut⟩ := (Cylinder.coherence_iff _).mp h
  exact ⟨μ,hμ,v,fun k => iff_of_eq (congrFun hcut k)⟩

end IU922
