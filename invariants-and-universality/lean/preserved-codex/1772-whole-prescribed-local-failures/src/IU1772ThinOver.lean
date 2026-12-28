import IU1772ThinDelta
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
local notation "U₀" => upper d₀ lbl
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "G₀" => upperFilter P₀ U₀ G
local notation "N₀" => extension U₀ G₀
variable (B : GroundZF M)

local notation "gu₀" => upper_generic d₀ hi lbl gen
local notation "Q₀" => quotient P₀ U₀ B gu₀
local notation "H₀" => residual P₀ U₀ B gu₀ G
local notation "ori" => original P₀ U₀ B gu₀

variable {a' f' b' g' : ZFSet.{u}}

include gen in
theorem joint_top (p q : (Q₀).Conditions)
    (ep : p.val = pack a f b g) (eq : q.val = pack a' f' b' g') :
    ∃ c u, (∃ r ∈ G₀, r.val = pair c u) ∧
      Lock c u a f ∧ Lock c u a' f' := by
  obtain ⟨r,hr,_,er⟩ := (over_iff (P := P₀) (Q := U₀) (G := G₀)).mp p.property |>.2
  obtain ⟨s,hs,_,es⟩ := (over_iff (P := P₀) (Q := U₀) (G := G₀)).mp q.property |>.2
  obtain ⟨v,hv,vr,vs⟩ := (gu₀).directed hr hs
  obtain ⟨c,_,u,_,ev,_⟩ := mem_pairSep.mp v.property
  have e₁ := (pair_inj.mp (er.symm.trans ep)).1
  have e₂ := (pair_inj.mp (es.symm.trans eq)).1
  have cm : pair c u ∈ (U₀).carrier := ev ▸ v.property
  have ca : pair a f ∈ (U₀).carrier := e₁ ▸ r.property
  have cb : pair a' f' ∈ (U₀).carrier := e₂ ▸ s.property
  unfold InternalForcing.le at vr vs
  rw [ev,e₁] at vr
  rw [ev,e₂] at vs
  exact ⟨c,u,⟨v,hv,ev⟩,(top_order d₀ lbl cm ca).mp vr,(top_order d₀ lbl cm cb).mp vs⟩

theorem merge_over (hn : n ∈ M) (reg : Regular M n) (p q : (Q₀).Conditions)
    (ep : p.val = pack a f b g) (eq : q.val = pack a' f' b' g')
    (l : Lock (b ∪ b') (g ∪ g') b g) (l' : Lock (b ∪ b') (g ∪ g') b' g') :
    Compatible Q₀ p q := by
  obtain ⟨c,u,⟨r,hr,er⟩,m,m'⟩ := joint_top d₀ hi lbl gen B p q ep eq
  have W := d₀.space
  have cp := (d₀.site_iff hi lbl).mp (ori p).property
  have cq := (d₀.site_iff hi lbl).mp (ori q).property
  change Prep M n t e p.val at cp
  change Prep M n t e q.val at cq
  rw [ep] at cp
  rw [eq] at cq
  obtain ⟨am,fm,bm,gm,_,v,s⟩ := rows_iff.mp cp
  obtain ⟨am',fm',bm',gm',_,v',s'⟩ := rows_iff.mp cq
  have cm : pair c u ∈ (U₀).carrier := er ▸ r.property
  obtain ⟨cM,uM,top⟩ := (top_iff d₀ lbl).mp cm
  have h : Prep M n t e (pack c u (b ∪ b') (g ∪ g')) := rows_iff.mpr
    ⟨cM,uM,W.union bm bm',W.union gm gm',top,tier_union W hn reg bm bm' v v',
      fun _ k => (mem_union.mp k).elim (fun e => m.2.1 (s e)) (fun e => m'.2.1 (s' e))⟩
  have x : pack c u (b ∪ b') (g ∪ g') ∈ (Q₀).carrier :=
    (over_iff (P := P₀) (Q := U₀) (G := G₀)).mpr
      ⟨(d₀.site_iff hi lbl).mpr h,r,hr,pair (b ∪ b') (g ∪ g'),by rw [er]; rfl⟩
  let z : (Q₀).Conditions := ⟨_,x⟩
  refine ⟨z,(le_iff P₀ U₀ B gu₀ (p := z) (q := p)).mpr ?_,
    (le_iff P₀ U₀ B gu₀ (p := z) (q := q)).mpr ?_⟩
  · change pair (pack c u (b ∪ b') (g ∪ g')) p.val ∈ (P₀).orderCode
    rw [ep]
    exact (d₀.order_iff hi lbl).mpr ⟨h,cp,rows_iff.mpr
      ⟨cM,uM,W.union bm bm',W.union gm gm',rows_iff.mpr ⟨am,fm,bm,gm,m,l⟩⟩⟩
  change pair (pack c u (b ∪ b') (g ∪ g')) q.val ∈ (P₀).orderCode
  rw [eq]
  exact (d₀.order_iff hi lbl).mpr ⟨h,cq,rows_iff.mpr
    ⟨cM,uM,W.union bm bm',W.union gm gm',rows_iff.mpr ⟨am',fm',bm',gm',m',l'⟩⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
