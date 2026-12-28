import IU1772SuccessorExtend
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (W : Space M) (P : InternalForcing M) (hn : n ∈ M) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y)
local notation "Q₀" => firstOrder W hn ht hy
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
variable (d : Iteration (together W P (firstOrder W hn ht hy)) n t e R B₀ V Γ) (je : j ∈ e) (jk : pair j K ∈ B₀)
local notation "J₀" => Space.down W (Iteration.em d) je
local notation "Q₁" => Prefix.stage d J₀
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => guest M t C₁ K
local notation "H₁" => pull M (prod t t) C₁ (host M t C₀)
local notation "U₁" => wire M (prod t t) C₁ R j
local notation "D₂" => inputAt d je jk
local notation "N₂" => Inputs.next D₂
local notation "X₂" => InternalForcing.carrier N₂
local notation "Y₂" => InternalForcing.orderCode N₂

local notation "b₀" => pair p (pair a f)
local notation "v₀" => pair b₀ u
local notation "L₀" => lifted W P Q₀ n t


theorem miss_bound (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D)
    (idx : Indexed M C₁) (closed : ClosedAt Q₁ n)
    (eq : U₁ = pull M (prod t t) C₁ (L₀ T))
    {G : Set (N₂).Conditions} (gen : Generic N₂ G)
    {Z : Code N₂} (rd : ReadsTable N₂ (D₂).TagEvents Z)
    (hx : x ∈ t) (miss : x ∉ imageDomain t (Z.get G)) :
    let G₁ := (D₂).prefixFilter G
    let Gp := front W P Q₀ (baseFilter A₀ Q₁ G₁)
    ∃ p ∈ Gp, ∃ a ∈ M, a ⊆ t ∧ SmallIn M n a ∧ BoundedBelow P n t T x a p := by
  intro G₁ Gp
  obtain ⟨r,hr,avoid⟩ := ((D₂).missed_iff gen rd hx).mp miss
  obtain ⟨v,vm,g,gs,er,_⟩ := mem_pairSep.mp r.property
  have m : pair v g ∈ X₂ := er ▸ r.property
  have no : ¬ Uses t j x g := avoid _ _ m (by rw [← er]; exact (N₂).refl r)
  have mv : (⟨_,vm⟩ : (Q₁).Conditions) ∈ G₁ := ⟨g,r,hr,er⟩
  obtain ⟨s,hs,sv,dec⟩ := generic_decide W hn d.reg.1.1 idx closed (D₂).guest
    ht J₀ hx gs ((D₂).generic gen) mv
  obtain ⟨ms,ls⟩ := (D₂).lift_prefix m s.property sv
  obtain ⟨a₀,am,u,_,es⟩ := mem_prod.mp (bounded d s.property)
  obtain ⟨p,hp,a,f,hf,rfl⟩ := decompose W P hn ht hy am
  have gp : (⟨p,hp⟩ : P.Conditions) ∈ Gp :=
    ⟨_,hf,⟨_,am⟩,⟨s,hs,u,es⟩,rfl⟩
  have vm' : pair (pair p (pair a f)) u ∈ C₁ := es ▸ s.property
  rw [es] at ms ls dec
  obtain ⟨b,k,hb,ind,cover⟩ :=
    grow_all W hn d.reg ht hy J₀ gs ((D₂).carrier.mp ms).2.2 hf
  obtain ⟨_,a',_,fm,_⟩ := (first_iff hy).mp hf
  obtain ⟨sub,bm,small,km,_⟩ := (first_iff hy).mp hb
  have le : pair (pair b k) (pair a f) ∈ (Q₀).orderCode :=
    rel_pair.mpr ⟨hb,hf,(cmp_iff bm km a' fm).mpr ind⟩
  have pm : pair p (pair b k) ∈ C₀ := pair_mem_prod.mpr ⟨hp,hb⟩
  have lo := (together_le W P Q₀ hp hb hp hf).mpr ⟨P.refl ⟨p,hp⟩,le⟩
  obtain ⟨z,l⟩ := strengthen d (im := J₀) (fun _ => d.ord.1 _ je _) (d.ord.sub je) vm' pm lo
  obtain ⟨v',vle⟩ := (D₂).lift_prefix ms z l
  have down : (Q₁).le ⟨_,z⟩ ⟨_,vm'⟩ := l
  have lr : pair (pair (pair (pair p (pair a f)) u) g) r.val ∈ Y₂ := by
    rw [er]
    exact ls
  have l' := (N₂).trans (p := ⟨_,v'⟩) (q := ⟨_,ms⟩) (r := r) vle lr
  refine ⟨_,gp,b,bm,sub,small,?_⟩
  intro q lq y yt win
  by_contra fresh
  obtain ⟨r₁,b₁,m₁,s₁,y₁⟩ := add_image W P hn ht hy d je jk hd dn hi eq hx v' no cover
    (fun _ h _ hw k => decided_mono down (dec _ h _ hw k)) q.property lq yt fresh win
  exact avoid _ _ m₁ ((N₂).trans (p := ⟨_,m₁⟩) (q := ⟨_,v'⟩) (r := r) s₁ l') y₁

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
