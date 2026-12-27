import IU222ThreeSystems
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q : Real M → Prop} {r : Real M} {l h n : N M}

def Hits (l : N M) (P : Real M → Prop) (r : Real M) (a : N M) :=
  a < twice l ∧ P (shifts a r)

def Crowded (l : N M) (P : Real M → Prop) (r : Real M) :=
  l ≤ count (Hits l P r)

theorem crowdD (l : N M) {P : Γ → Real M → Prop} {r : Γ → Real M} (_v : RV A r)
    (g : D A.up (fun t => P t.1 (shifts (asN M t.2) (r t.1)))) :
    D A (fun t => Crowded l (P t) (r t)) := by
  let i := Num.norm (V.last A)
  exact (Num.const l).le (countD (P:=fun t => Hits l (P t) (r t))
    ((i.lt (Num.const _)).and g))

theorem crowdedD (l : N M) (p : Region M P) : Region M (Crowded l P) := by
  intro Γ A r v
  exact crowdD l v (p (shiftsD (Num.norm (V.last _)) v.up))

theorem hits_card (l : N M) (p : Region M P) (r : Real M) :
    IU821FO.Card (Hits l P r) (count (Hits l P r)) :=
  counted (fun i => (i.lt (Num.const _)).and (p (shiftsD i (RV.const _))))
    ⟨_,fun _ => And.left⟩

theorem crowd_up (p : Region M P) (q : Region M Q) (z : ∀ r, P r → Q r)
    (v : Crowded l P r) : Crowded l Q r :=
  ll v ((hits_card l p r).subset (hits_card l q r) (fun _ e => ⟨e.1,z _ e.2⟩))

def Marked (M : Model.{u}) (c : M.obj) (h n : N M) (r : Real M) :=
  M.mem (M.ordered (cp h n).v r.v) c

theorem markedD {c : Γ → M.obj} {h n : Γ → N M} {r : Γ → Real M}
    (a : V A c) (b : Num A h) (u : Num A n) (v : RV A r) :
    D A (fun t => Marked M (c t) (h t) (n t) (r t)) :=
  ((b.cp u).v.ord v.v).mem a

def StagesD (M : Model.{u}) (H : N M → N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {h n : Γ → N M} {r : Γ → Real M},
    Num A h → Num A n → RV A r → D A (fun t => H (h t) (n t) (r t))

theorem stages_code {H : N M → N M → Real M → Prop} (d : StagesD M H) :
    ∃ c, ∀ h n r, Marked M c h n r ↔ H h n r := by
  let B := M.power (M.power (M.power M.omega))
  let Y := fun z => ∃ i : N M, ∃ r : Real M,
    z = M.ordered i.v r.v ∧ H (lo i) (hi i) r
  have y : D (base M) Y := by
    let i := (Num.norm (V.last (base M))).up
    let r := RV.view (V.last (base M).up)
    exact D.exN (D.exR (((V.root M).up.up.eq (i.v.ord r.v)).and (d i.lo i.hi r)))
  obtain ⟨c,g⟩ := sep B y
  refine ⟨c,fun h n r => ?_⟩
  rw [Marked,g]
  constructor
  · rintro ⟨_,i,s,e,v⟩
    have a := op_inj e
    rwa [← N.ext a.1,← Real.ext a.2,lo_cp,hi_cp] at v
  exact fun e => ⟨pair_bound ((M.power_spec _ _).mpr (ord_sub _))
    ((M.power_spec _ _).mpr r.sub),_,_,rfl,by rw [lo_cp,hi_cp]; exact e⟩

end IU222FO.Decode
