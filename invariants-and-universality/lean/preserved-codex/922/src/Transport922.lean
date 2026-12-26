import Refine922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open TypicalConstantSelection (Cert Projection fieldRead cert_ex cert_all cp_imp)
open JPCube.Effective (Ar Fn RealVar)

abbrev Entry := ℕ × ℕ × Option Bool

def request (q : Q) (e : Entry) :=
  pair (left e.1) (slot q (left e.1) (right e.1)) = e.2.1 ∧ mask q e.1 = e.2.2

def observed (x : X) (e : Entry) :=
  (right (x e.1) == 1) = e.2.2.getD (left (x e.2.1) == 1)

theorem witness_cert {α : Type} [Primcodable α] {p : RealVar → α → Prop} (h : Ar p) :
    Cert (fun _ i => ∃ r, p r i) := by
  classical
  obtain ⟨t,ht,e⟩ := (ar_both h).1.exists_real
  refine ⟨_,pre ht (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)),fun _ i => ?_⟩
  refine Iff.trans ?_ (e i)
  constructor
  · rintro ⟨r,hr⟩
    let x : X := fun j => if r j then 0 else 1
    have eq : truth x = r := by funext j; by_cases g : r j <;> simp [truth,x,g]
    exact ⟨x,by rwa [eq]⟩
  exact fun ⟨x,hx⟩ => ⟨truth x,hx⟩

variable {q : Q}

theorem request_ar {d : RealVar → Q} (hm : Fn (fun a => mask (d a))) :
    Ar (fun a (i : Entry) => request (d a) i) := by
  have j : Fn (fun a i => slot (d a) (left i) (right i)) :=
    pair_fn (.lift (pl.comp pr).to_comp)
      ((count_fn hm).sub (pl.pair ((pl.comp pr).pair (pr.comp pr))).to_comp)
  exact (((pair_fn (.lift pl.to_comp) j).sub Computable.fst |>.eq
    (.lift (Computable.fst.comp Computable.snd))).conj
    ((hm.sub Computable.fst).eq (.lift (Computable.snd.comp Computable.snd))))

theorem request_cert (h : JPCube.Hyperarithmetic (mask q)) :
    Cert (fun _ i => request q i) := by
  obtain ⟨v,hv,⟨r,hr⟩,hu⟩ := hyp_oracle h
  let decode : RealVar → Q := fun a => asQ (extract a)
  have hm : Fn (fun a => mask (decode a)) := by
    simp only [decode,mask_asQ]
    exact extract_fn
  have aux := request_ar hm
  have v' := (hv.sub (Computable.const (α := Entry) ())).conj aux
  have e (a) (ha : v a) : decode a = q := by simp only [decode,hu _ ha,asQ_mask]
  apply (witness_cert v').congr
  intro x i
  exact ⟨fun ⟨a,ha,g⟩ => e a ha ▸ g,fun g => ⟨r,hr,by rwa [e r hr]⟩⟩

theorem observed_cert : Cert observed := by
  have i : Primrec (fun a : Entry × S × S => a.1.1) := Primrec.fst.comp Primrec.fst
  have j : Primrec (fun a : Entry × S × S => a.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have z : Primrec (fun a : Entry × S × S => a.2.1) := Primrec.fst.comp Primrec.snd
  have l := Primrec.list_length.comp z
  have c := cp_imp ((Primrec.nat_lt.comp i l).and (Primrec.nat_lt.comp j l)).computablePred
    (Primrec.eq.comp
      (Primrec.beq.comp (pr.comp ((Primrec.list_getD 0).comp z i)) (Primrec.const 1))
      (Primrec.option_getD.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.beq.comp (pl.comp ((Primrec.list_getD 0).comp z j)) (Primrec.const 1)))).computablePred
  refine ⟨_,c,fun x a => ?_⟩
  change observed x a ↔ ∃ _ : X, ∀ m, a.1 < (pref x m).length ∧ a.2.1 < (pref x m).length →
    observed (fun k => (pref x m).getD k 0) a
  simp only [len,observed]
  constructor
  · exact fun g => ⟨x,fun m h => by rwa [get x h.1,get x h.2]⟩
  rintro ⟨_,g⟩
  have u : a.1 < max a.1 a.2.1 + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  have v : a.2.1 < max a.1 a.2.1 + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  simpa only [get x u,get x v] using g _ ⟨u,v⟩

theorem fill_cert (h : JPCube.Hyperarithmetic (mask q)) :
    Cert (fun x (_ : Unit) => array (right ∘ x) = fill q (proj x)) := by
  have g := cert_ex (r := fun x i b => request q (i,b) ∧ observed x (i,b))
    ((request_cert h).inter observed_cert)
  apply (cert_all (r := fun x (_ : Unit) i => ∃ b, request q (i,b) ∧ observed x (i,b))
    (g.comp Primrec.snd)).congr
  intro x _
  constructor
  · intro e
    funext r k
    obtain ⟨⟨j,b⟩,⟨hj,hb⟩,ho⟩ := e (pair r k)
    dsimp only at hj hb
    subst j b
    simpa only [observed,array,fill,proj,Function.comp_apply,left,right,unpair_pair,mask] using ho
  intro e i
  refine ⟨(pair (left i) (slot q (left i) (right i)),mask q i),⟨rfl,rfl⟩,?_⟩
  simpa only [observed,array,fill,proj,Function.comp_apply,left,right,mask,pair_unpair]
    using congrFun (congrFun e i.unpair.1) i.unpair.2

def pull (q : Q) (P : Set (W × X)) := {p : W × X | (fill q p.1,p.2) ∈ P}

theorem pull_an (hq : JPCube.Hyperarithmetic (mask q)) {P : Set (W × X)}
    (h : Projection fieldRead P) : Projection fieldRead (pull q P) := by
  obtain ⟨t,ht,e⟩ := fill_cert hq
  have a : an (fun x _ => array (right ∘ x) = fill q (proj x)) :=
    ⟨_,pre ht ((Primrec.const ()).pair
      (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))),fun x _ => e x ()⟩
  obtain ⟨s,hs,g⟩ := field_read h
  have b : an (fun x y => (array (right ∘ x),y) ∈ P) := by
    have f : Primrec (fun a : T => a.1.map right) :=
      Primrec.list_map Primrec.fst (Primrec₂.mk (pr.comp Primrec.snd))
    refine ⟨_,pre hs (f.pair Primrec.snd),fun x y => ?_⟩
    simpa only [pref,List.map_map] using g (right ∘ x) y
  have u : rc (Set.univ : Set X) :=
    ⟨fun _ => 0 = (0 : ℕ),(Primrec.eq.comp (Primrec.const _) (Primrec.const _)).computablePred,
      fun _ => by simp⟩
  have c := projected_an u (an_and a b)
  suffices projected Set.univ (fun x y =>
      array (right ∘ x) = fill q (proj x) ∧ (array (right ∘ x),y) ∈ P) = pull q P by
    rw [← this]
    exact c
  ext ⟨w,y⟩
  constructor
  · rintro ⟨x,_,hx,hg,hp⟩
    change (fill q w,y) ∈ P
    rw [hg,show proj x = w from hx] at hp
    exact hp
  · intro hp
    let x := prod w (flat (fill q w))
    have hx : proj x = w := proj_prod _ _
    have he : right ∘ x = flat (fill q w) := by funext i; simp [x,prod,right]
    refine ⟨x,Set.mem_univ _,hx,?_,?_⟩
    · rw [he,array_flat,hx]
    rw [he,array_flat]
    exact hp

theorem pull_delta (hq : JPCube.Hyperarithmetic (mask q)) {P : Set (W × X)}
    (h : TypicalConstantSelection.LightfaceDelta11 P) :
    TypicalConstantSelection.LightfaceDelta11 (pull q P) :=
  ⟨pull_an hq h.1,pull_an hq h.2⟩

end IU922
