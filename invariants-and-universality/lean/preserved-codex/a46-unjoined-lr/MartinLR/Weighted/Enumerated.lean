import MartinLR.Weighted.Tags
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
variable {V : N M → N M → Prop} {L : Table M} {D : Real M} {C : N M}

def Verifier (B : Real M) (V : N M → N M → Prop) :=
  Check (bit B) (fun i => V (lo i) (hi i))
def seen (V : N M → N M → Prop) (t x : N M) :=
  ∃ e, e < t ∧ V x e
def listed (V : N M → N M → Prop) (x : N M) :=
  ∃ e, V x e
def approx (V : N M → N M → Prop) (x t : N M) :=
  allocation (seen V t) x t

theorem Verifier.test (v : Verifier B V) (d : Computes (bit B) a) (e : Computes (bit B) b) :
    Check (bit B) (fun i => V (a i) (b i)) :=
  (Check.pre v (d.pair e)).congr fun _ => by simp

theorem Verifier.scans (v : Verifier B V) (d : Computes (bit B) a) (e : Computes (bit B) b) :
    Check (bit B) (fun i => seen V (a i) (b i)) :=
  checkSome (T:=fun i => V (b i)) (v.test (e.ap ident.left) ident.right) d

theorem Verifier.localSeen (v : Verifier B V) (t : N M) : LocalPred M (seen V t) :=
  (v.scans (kon _) ident).localPred

theorem Verifier.localAll (v : Verifier B V) : LocalPred M (listed V) :=
  (jump_query (P:=V) v).localPred

theorem Verifier.comp (v : Verifier B V) : Effective B (approx V) := by
  apply collectPC (F:=fun i => units (seen V (hi i)) (lo i)) ident.right
  apply tallyPC (T:=fun i j => seen V (hi (lo i)) (cp (lo (lo i)) (cp (hi i) j)))
    _ (stretchPC (kon 1) ident.right.succ)
  exact v.scans ident.left.left.right
    (ident.left.left.left.pair (ident.left.right.pair ident.right))

theorem Verifier.increasing (v : Verifier B V) : Rising (approx V) :=
  rise_of_step v.comp fun _ t => ll (alloc_step (v.localSeen t) _ _) <|
    alloc_mono (v.localSeen t) (v.localSeen (S t)) _ _ <|
      fun _ ⟨j,l,h⟩ => ⟨j,IU823FO.trans l (next _),h⟩

theorem Verifier.mass (v : Verifier B V) (b : BoundedMass (allocation (listed V)) C) :
    BoundedMass (approx V) C := by
  intro h t
  apply ll _ (b h t)
  apply sigma_mono (v.comp.rows t) (allocRows v.localAll t)
  intro n _
  apply sigma_mono (v.comp.columns _ _) (allocCols v.localAll _ _)
  intro w _
  exact alloc_mono (v.localSeen t) v.localAll _ _ fun _ ⟨j,_,e⟩ => ⟨j,e⟩

theorem Verifier.catches (v : Verifier B V) (x s : N M) :
    ∃ t, s ≤ t ∧ ∀ l, l < s → ∀ j, j < pow (S l) →
      listed V (cp x (cp l j)) → seen V t (cp x (cp l j)) := by
  let a := fun l j => cp x (cp l j)
  let P := fun l j t => listed V (a l j) → seen V t (a l j)
  have d {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
      (u : Num A i) (q : Num A j) (r : Num A k) :
      IU823FO.D A (fun z => P (i z) (j z) (k z)) := by
    let w := (Num.const x).cp (u.cp q)
    apply (v.localAll w).imp
    apply IU823FO.D.exN
    let g := Num.norm (IU823FO.V.last A)
    apply (g.lt r.up).and
    simpa only [lo_cp,hi_cp] using (Check.localPred v (w.up.cp g))
  have m (l j t u : N M) (r : t ≤ u) (h : P l j t) : P l j u := by
    intro b
    obtain ⟨e,k,y⟩ := h b
    exact ⟨e,tll k r,y⟩
  have r (l j : N M) : ∃ t, P l j t := by
    by_cases e : listed V (a l j)
    · obtain ⟨p,h⟩ := e
      exact ⟨S p,fun _ => ⟨p,next _,h⟩⟩
    exact ⟨0,fun h => (e h).elim⟩
  let Q := fun l t => ∀ j, j < pow (S l) → P l j t
  have y : SeqDef M Q := by
    intro Γ A i j u w
    apply IU823FO.D.allN
    let g := Num.norm (IU823FO.V.last A)
    exact (g.lt (powD u.up.s)).imp (d u.up g w.up)
  obtain ⟨t,z⟩ := simultaneous y s (fun l _ =>
    simultaneous (P:=P l) (fun i j => d (Num.const _) i j) _ (fun j _ => r l j) (m l))
    (fun l _ _ e b j k => m l j _ _ e (b j k))
  exact ⟨plus t s,leQ _ _,fun l h j k => m l j _ _ (leP _ _) (z l h j k)⟩

theorem Verifier.covers (v : Verifier B V) (x p q : N M)
    (a : Above (allocation (listed V)) x p q) : Above (approx V) x p q := by
  obtain ⟨s,g⟩ := a
  obtain ⟨t,l,h⟩ := v.catches x s
  have k : allocation (listed V) x s ≤ allocation (seen V t) x s :=
    collect_mono (unitsIn v.localAll _) (unitsIn (v.localSeen t) _)
      fun i r => units_mono v.localAll (v.localSeen t) _ _ (h i r)
  have d : Effective B (allocation (seen V t)) := by
    apply collectPC (F:=fun i => units (seen V t) (lo i)) ident.right
    apply tallyPC (T:=fun i j => seen V t (cp (lo (lo i)) (cp (hi i) j)))
      _ (stretchPC (kon 1) ident.right.succ)
    exact v.scans (kon _) (ident.left.left.left.pair (ident.left.right.pair ident.right))
  refine ⟨t,?_⟩
  have b := rise_of_step d (alloc_step (v.localSeen t)) x s t l
  have z := tll (stretch_lt t (tll g (stretch_mono _ k))) (by
    rw [stretch_swap]; exact stretch_mono q b)
  rw [stretch_swap p,stretch_swap (allocation (seen V t) x t)] at z
  exact (total _ _).resolve_left (fun a => nlt (stretch_mono s a) z)

theorem rank_from_enumeration (u : Semimeasure X L) (r : TLe D X) (v : Verifier B V)
    (sub : ∀ n w l j, TrueTag L D (tag n w l j) → listed V (tag n w l j))
    (b : BoundedMass (allocation (listed V)) C) :
    ∃ G : Fn M, Computes (bit (jump (jump B))) G ∧ (∀ n, Ordering n (G n)) ∧
      Summable L D G (ev C) := by
  refine ⟨orderCode (approx V),v.comp.code,v.comp.ordering,
    weighted_series u.comp v.comp v.increasing (v.mass b) ?_⟩
  intro n p q h
  obtain ⟨s,k⟩ := h
  apply v.covers
  refine ⟨s,tll k (stretch_mono _ ?_)⟩
  have y : allocation (TrueTag L D) (cp n (Cyl D n)) s ≤ allocation (listed V) (cp n (Cyl D n)) s :=
    collect_mono (unitsIn (u.check r).localPred _) (unitsIn v.localAll _) fun l _ =>
      units_mono (u.check r).localPred v.localAll _ _ fun j _ => sub _ _ l j
  rwa [u.tag_price r,ite_eq_left rfl] at y

end MartinLR.Weighted
