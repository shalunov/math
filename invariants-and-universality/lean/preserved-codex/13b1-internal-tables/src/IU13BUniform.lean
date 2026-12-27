import IU13BInverses

/-! Countably many downward closed requirements in the first forcing.
The diagonal construction uses a ground relation and a sequence in
the ground, so closure applies even for a countable transitive set. -/
noncomputable section
namespace IU13B.Factor
open IU13B.Arith IU13B.First.Ground IUActualGroundForcing ZFSet
open IU13B.Internal IU13B.Tables
variable {M : Z} {P : InternalForcing M}

namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack

def decides (c o r i p : Tm) :=
  Ab c fun q => implies (both (member (op q p) o) (member (op q i) r)) (member (op p i) r)

def schedule : Formula :=
  (fun (c o r n z : Tm) => Eb n fun i => Eb c fun x => Eb c fun y =>
    both (equal z (op i (op x y))) (both (member (op y x) o) (decides c o r i y)))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) 5

def diagonal : Formula :=
  (fun (c o r n p : Tm) => Ab n fun i => decides c o r i p)
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) 5

theorem schedule_ok : schedule.Scoped 5 := by decide
theorem diagonal_ok : diagonal.Scoped 5 := by decide
end Form

def Decided (P : InternalForcing M) (R i p : Z) :=
  ∀ q ∈ P.carrier, pair q p ∈ P.orderCode ∧ pair q i ∈ R → pair p i ∈ R

def Persistent (P : InternalForcing M) (R : Z) :=
  ∀ ⦃p q : P.Conditions⦄, P.le q p → ∀ ⦃i : Z⦄, pair p.val i ∈ R → pair q.val i ∈ R

theorem uniform (A : Assigned P) (B : ModelsGround M) (U : SequenceFragment M)
    (sep : Separates M) {K : Set P.Conditions} (hg : Generic P K)
    {R : Z} (hr : R ∈ M) (mono : Persistent P R) :
    ∃ p ∈ K, ∀ i ∈ omegaSet, (∃ q ∈ K, pair q.val i ∈ R) → pair p.val i ∈ R := by
  have cv : Params M [omegaSet,R,P.orderCode,P.carrier] :=
    cons (cons (cons (cons (by simp [Params]) P.carrier_mem) P.order_mem) hr) U.omega_mem
  have base := B.checkFragment P
  have box := base.prod U.omega_mem (base.prod P.carrier_mem P.carrier_mem)
  have sc : DecisionFormula.Separate M (prod omegaSet (prod P.carrier P.carrier)) (fun z =>
      ∃ i ∈ omegaSet, ∃ x ∈ P.carrier, ∃ y ∈ P.carrier,
        z = pair i (pair x y) ∧ pair y x ∈ P.orderCode ∧ Decided P R i y) :=
    cut P B sep _ cv _ Form.schedule_ok box
  obtain ⟨S,hs,s⟩ := sc
  have steps (i : Z) (hi : i ∈ omegaSet) (x : Z) (hx : x ∈ P.carrier) :
      ∃ y ∈ P.carrier, pair i (pair x y) ∈ S := by
    have put (y : P.Conditions) (l : P.le y ⟨_,hx⟩) (h : Decided P R i y.val) :
        ∃ y ∈ P.carrier, pair i (pair x y) ∈ S := by
      have m := pair_mem_prod.mpr ⟨hi,pair_mem_prod.mpr ⟨hx,y.property⟩⟩
      exact ⟨_,y.property,(s _ (P.down box m)).mpr ⟨m,_,hi,_,hx,_,y.property,rfl,l,h⟩⟩
    by_cases k : ∃ y : P.Conditions, P.le y ⟨_,hx⟩ ∧ pair y.val i ∈ R
    · obtain ⟨y,l,h⟩ := k
      exact put y l (fun _ _ _ => h)
    · exact put ⟨_,hx⟩ (P.refl _) (fun _ m h => (k ⟨⟨_,m⟩,h⟩).elim)
  have diag : DecisionFormula.Separate M P.carrier (fun z =>
      ∀ i ∈ omegaSet, Decided P R i z) :=
    cut P B sep _ cv _ Form.diagonal_ok P.carrier_mem
  obtain ⟨D,hd,d⟩ := diag
  have dense (p : P.Conditions) : ∃ q : P.Conditions, P.le q p ∧ q.val ∈ D := by
    obtain ⟨v,hv,h₀,m,t⟩ := U.dc _ P.carrier_mem _ hs _ p.property steps
    let w (n : ℕ) : P.Conditions := ⟨v n,m n⟩
    have jump (n : ℕ) : P.le (w (n+1)) (w n) ∧ Decided P R (digit n) (w (n+1)).val := by
      obtain ⟨i,_,x,_,y,_,e,l,h⟩ := ((s _ (P.down hs (t n))).mp (t n)).2
      obtain ⟨rfl,f⟩ := pair_inj.mp e
      obtain ⟨rfl,rfl⟩ := pair_inj.mp f
      exact ⟨l,h⟩
    obtain ⟨q,_,l⟩ := closed_in_ground P A base U w hv (fun n => (jump n).1)
    have e : w 0 = p := Subtype.ext h₀
    refine ⟨_,e ▸ l 0,(d _ (P.down P.carrier_mem q.property)).mpr ⟨q.property,?_⟩⟩
    intro i hi z hz k
    obtain ⟨n,rfl⟩ := mem_range.mp hi
    exact mono (l (n+1)) ((jump n).2 _ hz ⟨P.trans (p := ⟨_,hz⟩) k.1 (l (n+1)),k.2⟩)
  obtain ⟨p,hp,f⟩ := hg.meets hd (fun _ h => ((d _ (P.down hd h)).mp h).1) dense
  refine ⟨p,hp,?_⟩
  rintro i hi ⟨q,hq,k⟩
  obtain ⟨t,_,x,y⟩ := hg.directed hp hq
  exact ((d _ (P.down hd f)).mp f).2 i hi _ t.property ⟨x,mono y k⟩

end IU13B.Factor
