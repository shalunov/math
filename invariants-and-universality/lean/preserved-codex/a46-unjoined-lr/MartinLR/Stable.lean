import MartinLR.Robust
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Signed
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100

theorem deepD (h : Data F v₀ E i u β Δ) (e : N M) (n : Num C I)
    (g : Num C J) (l : Num C K) (y : RV C X) (m : RV C Y) (s : RV C Z) :
    D C (fun z => Deep β Δ e (I z) (J z) (K z) (X z) (Y z) (Z z)) := by
  have b : RV C (fun z => β (X z)) := h.rows.bases.graph y
  have c : RV C (fun z => Δ (X z)) := h.rows.charts.graph y
  apply D.and (emitsD b c m (Num.const _) n g s)
  apply D.allN; apply D.allN
  let k := (Num.norm (V.last C)).up
  let p := Num.norm (V.last C.up)
  exact (l.up.up.le k).imp ((stretchD (Num.const 1) p).le
    (quoteD (h.graph y).up.up (((Num.const e).cp n).cp g).up.up (m.join s).up.up k p).lo.s)

def W (β Δ : Real M → Real M) (f : Fn M) (x m : Real M) (e : N M) :=
  orderProcess (β ∘ v f x) (Δ ∘ v f x) m e

/-- Surviving cells must work for every representative of the input
cylinder and every nearby array and inner tape. -/
def Stable (β Δ : Real M → Real M) (f : Fn M) (x m P : Real M) (e n l : N M) (t : Real M) :=
  stage P 0 l t ∨ ∃ g, ∀ r y' m' s', Agree t r l → Agree (v f x (pairPart r)) y' l →
    Agree m m' l → Agree (seedPart r) s' l → Deep β Δ e n g l y' m' s'

theorem stableD (h : Data F v₀ E i u β Δ) (a : Clock f)
    (x m P : Real M) (e : N M) (n : Num C I) (l : Num C J) (t : RV C X) :
    D C (fun z => Stable β Δ f x m P e (I z) (J z) (X z)) := by
  apply D.or (stageD (RV.const _) (Num.const _) l t)
  apply D.exN; apply allR; apply allR; apply allR; apply allR
  let g := (Num.norm (V.last C)).up.up.up.up
  let r := (RV.view (V.last C.up)).up.up.up
  let y := (RV.view (V.last C.up.up)).up.up
  let m' := (RV.view (V.last C.up.up.up)).up
  let s' := RV.view (V.last C.up.up.up.up)
  let k := l.up.up.up.up.up
  let d := vD (FnV.fixed a.inside) (RV.const x) (pairD r)
  exact (agreeD t.up.up.up.up.up r k).imp ((agreeD d y k).imp
    ((agreeD (RV.const m) m' k).imp ((agreeD (seedD r) s' k).imp
      (deepD h e n.up.up.up.up.up g k y m' s'))))

theorem Stable.mono (a : Stable β Δ f x m P e n l t) (b : l ≤ k) :
    Stable β Δ f x m P e n k t := by
  rcases a with j|⟨g,h⟩
  · exact .inl (stage_mono b _ j)
  refine .inr ⟨g,fun r y m s q w c d => ?_⟩
  have A := h r y m s (q.mono b) (w.mono b) (c.mono b) (d.mono b)
  exact ⟨A.1,fun k p v => A.2 k p (ll b v)⟩

theorem Stable.localAt (a : Stable β Δ f x m P e n l t) (b : Agree t r l) :
    Stable β Δ f x m P e n l r := by
  rcases a with j|⟨g,h⟩
  · exact .inl (stageL _ _ _ _ _ b j)
  exact .inr ⟨g,fun r y m s q => h r y m s (fun i v => (b i v).trans (q i v))⟩

theorem ready (h : Data F v₀ E i u β Δ) (a : Clock f)
    (p : Weighted.Piece P x y J₀ j q (W β Δ f x m e)) (n : N M) :
    ∃ l, ∀ t, Stable β Δ f x m P e n l t := by
  apply bounded_stage (P:=Stable β Δ f x m P e n)
    (fun l r => stableD h a _ _ _ _ (Num.const n) l r)
    (fun _ _ _ b v => v.localAt b) (fun _ _ h _ v => v.mono h)
  intro t
  by_cases b : OpenAt P 0 t
  · obtain ⟨l,u⟩ := (covered ..).mp b
    exact ⟨l,.inl u⟩
  obtain ⟨_,_,_,_,j⟩ := p.point t b
  have B := emitted (β:=β ∘ v f x) (Δ:=Δ ∘ v f x) (j n).2
  obtain ⟨l,R⟩ := robust h B
  let L := plus l (ev (pos f l))
  refine ⟨ev L,.inr ⟨W β Δ f x m e n t,fun r y' m' s' b c u w => ?_⟩⟩
  have t₀ := (pair_agree b (refl _)).mono (leQ l (ev (pos f l)))
  have d := (seed_agree b (refl _)).mono (leP l (ev (pos f l)))
  have z : l ≤ ev L := ll (leP _ _) (leP _ _)
  have s₀ : Agree (v f x (pairPart t)) (v f x (pairPart r)) l :=
    limit_local a (fun _ _ => rfl) t₀
  have D := R y' m' s' (fun i v => (s₀ i v).trans (c i (tll v z))) (u.mono z)
    (fun i v => (d i v).trans (w i (tll v z)))
  exact ⟨D.1,fun _ _ h => D.2 _ _ (ll z h)⟩

theorem uniform (h : Data F v₀ E i u β Δ) (a : Clock f)
    (p : Weighted.Piece P x y J₀ j q (W β Δ f x m e)) (d : N M) :
    ∃ l, ∀ n, n < d → ∀ t, Stable β Δ f x m P e n l t := by
  apply D.ind (r:=fun d => ∃ l, ∀ n, n < d → ∀ t, Stable β Δ f x m P e n l t) _ _ _ d
  · apply D.exN; apply D.allN
    let l := (Num.norm (V.last (base M))).up
    let n := Num.norm (V.last (base M).up)
    apply D.imp (n.lt (Num.norm (V.root M)).up.up)
    exact allR (stableD h a x m P e n.up l.up (RV.view (V.last _)))
  · exact ⟨0,fun n v => (lt0 n v).elim⟩
  rintro c ⟨l,b⟩
  obtain ⟨k,g⟩ := ready h a p c
  refine ⟨plus l k,fun n v r => ?_⟩
  rcases ltS.mp v with z|z
  · rw [z]; exact (g r).mono (leQ _ _)
  exact (b n z r).mono (leP _ _)

end MartinLR.Signed
