import IU1772CompatPrep
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Compat
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Groups (P : InternalForcing M) (t e : ZFSet.{u}) :=
  ∀ v : El e → ZFSet.{u}, Encoded M v → (∀ j, v j ∈ P.carrier) →
    Scheme M t e (fun j k => Joint P (v j) (v k))

theorem groups_cc (W : Space M) (c : Capacity M n t e) {P : InternalForcing M}
    (g : Groups P t e) : ChainCondition P e := by
  intro F fm fn
  have all (j : El e) : ∃ p : P.Conditions, pair j.val p.val ∈ F := by
    obtain ⟨p,h,_⟩ := fn.2 _ j.property
    exact ⟨⟨p,(pair_mem_prod.mp (fn.1 h)).2⟩,h⟩
  choose p edge using all
  have enc : Encoded M (fun j => (p j).val) := ⟨F,fm,fun j _ =>
    ⟨fun h => (fn.2 _ j.property).unique h (edge j),fun e => e.symm ▸ edge j⟩⟩
  obtain ⟨j,k,m,r,hr,s,u⟩ := (g _ enc (fun j => (p j).property)).realize W c
  exact ⟨_,j.property,_,k.property,m,p j,p k,edge j,edge k,⟨r,hr⟩,s,u⟩

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi

include lbl in
theorem stopped_cc (h : Hyp M D L) (c : Capacity M n t e) : ChainCondition P₀ e :=
  groups_cc d₀.space c (fun _ ev v => prep_scheme d₀ hi lbl h c ev v)

include lbl in
theorem ground_groups (h : Hyp M D L) (c : Capacity M n t e)
    (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y') :
    Groups (together d₀.space P₀ (firstOrder d₀.space hn ht hy)) t e := by
  have W := d₀.space
  let P := P₀
  let Q := firstOrder W hn ht hy
  have dt := c.lower.rt.1.1.1 _ c.lower.nt _ (d₀.true_labels hi lbl).1
  have m : Fits M t Q.carrier := first_size W h c dt hi hy
  intro v ev l
  have parts (j) : ∃ p q, v j = pair p q := by
    obtain ⟨p,_,q,_,eq⟩ := mem_prod.mp (l j)
    exact ⟨p,q,eq⟩
  choose p q eq using parts
  have a (j) : pair (p j) (q j) ∈ prod P.carrier Q.carrier := eq j ▸ l j
  have b (j) := (pair_mem_prod.mp (a j)).1
  have g (j) := (pair_mem_prod.mp (a j)).2
  have k : Encoded M (fun j => pair (p j) (q j)) := by rw [← funext eq];exact ev
  obtain ⟨x,y⟩ := unpack W c.upper.tm P.carrier_mem Q.carrier_mem b g k
  have u := prep_scheme d₀ hi lbl h c x b
  refine consequence (u.combine W c (equal_scheme W c m y g)) ?_
  intro i j w
  obtain ⟨⟨r,rm,rp,rq⟩,e⟩ := w
  rw [eq i,eq j,← e]
  have q' : pair (q i) (q i) ∈ Q.orderCode := Q.refl ⟨_,g i⟩
  exact ⟨_,pair_mem_prod.mpr ⟨rm,g i⟩,
    (together_le W P Q rm (g i) (b i) (g i)).mpr ⟨rp,q'⟩,
    (together_le W P Q rm (g i) (b j) (g i)).mpr ⟨rq,q'⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compat
end
