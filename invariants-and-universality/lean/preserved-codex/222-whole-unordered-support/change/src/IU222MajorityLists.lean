import IU222PacketSupply
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


open IU225.PackedProgram IU225.FiniteCert
set_option maxHeartbeats 16000000
variable {o : Fn M} {G : M.obj} {U : N M → Real M → N M} {r s : Real M}
    {B a z y c i j l b v : N M}

def DistinctVotes (l t : N M) :=
  ∀ i, i < S l → look t i < twice l ∧ ∀ j, j < S l → look t i = look t j → i = j

theorem votes_test (l : N M) {t : Fn M} (u : Computes o t) :
    Tests o (fun z => DistinctVotes l (t z)) := by
  unfold DistinctVotes
  apply Tests.allBelow _ (Computes.kon _)
  apply Tests.and (Tests.lt ((u.ap Computes.ident.left).look Computes.ident.right) (Computes.kon _))
  apply Tests.allBelow _ (Computes.kon _)
  have a := u.ap Computes.ident.left.left
  exact (Tests.eq (a.look Computes.ident.left.right) (a.look Computes.ident.right)).imp
    (Tests.eq Computes.ident.left.right Computes.ident.right)

theorem votes_meet {t : N M} {P : Real M → Prop} (d : Region M P) (v : ¬Crowded l P r)
    (q : DistinctVotes l t) : ∃ i, i < S l ∧ ¬ P (shifts (look t i) r) := by
  apply byContradiction
  intro h
  have u : IU821FO.Card (fun i => i < S l) (S l) :=
    IU821FO.Lists.card (f:=id) ⟨fun _ _ _ _ => id,fun a =>
      ⟨fun e => ⟨a,e,rfl⟩,by rintro ⟨i,e,rfl⟩; exact e⟩⟩ (Computes.ident (o:=bit r)).1
  have c := u.le (hits_card l d r) (f:=look t)
    (graph_exists ((Num.const _).look (Num.norm (V.root M))))
    (fun i e => ⟨(q i e).1,byContradiction fun f => h ⟨i,e,f⟩⟩)
    (fun i j e y => (q i e).2 j y)
  exact v (ll (.inr (next _)) c)

theorem votes_exist {P : Real M → Prop} (d : Region M P) (v : ¬Crowded l P r) :
    ∃ t, DistinctVotes l t ∧ ∀ i, i < S l → ¬ P (shifts (look t i) r) := by
  have u : IU821FO.Card (fun i => i < twice l) (twice l) :=
    IU821FO.Lists.card (f:=id) ⟨fun _ _ _ _ => id,fun a =>
      ⟨fun e => ⟨a,e,rfl⟩,by rintro ⟨i,e,rfl⟩; exact e⟩⟩ (Computes.ident (o:=bit r)).1
  have a : LocalPred M (Hits l P r) :=
    fun j => (j.lt (Num.const _)).and (d (shiftsD j (RV.const _)))
  have b : LocalPred M (Hits l (fun s => ¬P s) r) :=
    fun j => (j.lt (Num.const _)).and (d (shiftsD j (RV.const _))).neg
  have g := hits_card l (P:=fun s => ¬P s) (fun s => (d s).neg) r
  have w := union_count u (hits_card l d r) g a b (fun i e =>
    (em (P (shifts i r))).imp (fun h => ⟨e,h⟩) (fun h => ⟨e,h⟩))
  have z : l < count (Hits l (fun s => ¬P s) r) := by
    apply (split_lt _ _).resolve_right
    intro h
    have t := (split_lt _ _).resolve_right (show ¬ l ≤ count (Hits l P r) from v)
    have e := ll w (monoR _ h)
    rw [IU823FO.comm (count _) l] at e
    exact nlt e (strictR _ t)
  obtain ⟨c,p⟩ := g
  let t := tab (S l) (val M c)
  have e (i) (h : i < S l) : look t i = val M c i := look_tab (fnVal _ c) h
  have y (i) (h : i < S l) := p.has (tll h (Sle.mpr z))
  refine ⟨t,fun i h => ⟨?_,?_⟩,fun i h => ?_⟩
  · rw [e i h]; exact (y i h).1
  · intro j f
    rw [e i h,e j f]
    exact p.1 i j (tll h (Sle.mpr z)) (tll f (Sle.mpr z))
  rw [e i h]; exact (y i h).2

end IU222FO.Decode
