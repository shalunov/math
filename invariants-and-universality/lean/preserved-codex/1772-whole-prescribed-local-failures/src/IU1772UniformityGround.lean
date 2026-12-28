import IU1772UniformityParameters
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem base_sub (W : Space M) (lm : L ∈ M) (o : OrdinalSet L)
    {k : Nat} (t : Tower M L k U) : L ⊆ U := by
  induction k generalizing U with
  | zero =>
    have e : U = L := t
    exact e.symm ▸ (show L ⊆ L from fun _ k => k)
  | succ k ih =>
    obtain ⟨V,p,q⟩ := t
    exact fun _ l => (q.2 _).mpr ⟨W.down lm l,fun _ h => ih p (o.1 _ l _ h)⟩

theorem expand_base (W : Space M) (h : Hyp M D L) (o : OrdinalSet L)
    {k : Nat} (v : Tower M L k V) (idx : Indexed M V) (el : e ∈ L) (tl : t ∈ L) :
    ∃ U, Indexed M U ∧ Transitive U ∧ V ⊆ U ∧ prod e t ⊆ U := by
  obtain ⟨A,p⟩ := W.power idx.1
  obtain ⟨U,q⟩ := W.power p.1
  have ia := Indexed.power W h idx p
  have tr := (tower_transitive W o h.bound v).2
  have w : Tower M L (k+1) A := ⟨V,v,p⟩
  have ta := (tower_transitive W o h.bound w).2
  have u : Tower M L (k+2) U := ⟨A,w,q⟩
  have sub := base_sub W h.bound o v
  refine ⟨U,Indexed.power W h ia q,(tower_transitive W o h.bound u).2,?_,?_⟩
  · intro x l
    have xa := (p.2 x).mpr ⟨W.down idx.1 l,tr _ l⟩
    exact (q.2 _).mpr ⟨W.down p.1 xa,ta _ xa⟩
  intro z m
  obtain ⟨a,ae,b,bt,rfl⟩ := mem_prod.mp m
  have av := sub (o.1 _ el _ ae)
  have bv := sub (o.1 _ tl _ bt)
  have am := W.down idx.1 av
  have bm := W.down idx.1 bv
  refine (q.2 _).mpr ⟨W.pairing am bm,?_⟩
  intro x l
  rcases mem_insert_iff.mp l with rfl|r
  · exact (p.2 _).mpr ⟨singleton_mem W am,single_sub av⟩
  obtain rfl := mem_singleton.mp r
  exact (p.2 _).mpr ⟨W.double am bm,fun _ k => (mem_insert_iff.mp k).elim
    (fun e => e.symm ▸ av) (fun e => (mem_singleton.mp e).symm ▸ bv)⟩
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

include lbl B in
theorem bounds (h : Hyp M D L)
    (k : K ∈ books M (raw M (A₀).carrier n t e) t) (Z : Code P₀)
    (rd : ∀ G : Set (P₀).Conditions, Generic P₀ G → TrimRead P₀ G n t e (Z.get G)) :
    ∃ U, Indexed M U ∧ Transitive U ∧ prod e t ⊆ U ∧
      (∀ G : Set (P₀).Conditions, Generic P₀ G →
        bundle (fixed (e := e) d₀ hi hn ht hy K) ⊆ U) := by
  by_cases ex : ∃ G, Generic P₀ G
  · obtain ⟨G,g⟩ := ex
    obtain ⟨V,_,_,_,_,⟨m,l⟩,p,_⟩ := bounded_structure d₀ hi lbl g B hn ht hy h k
      (Z.mem G) (rd _ g)
    obtain ⟨A,i,r,b⟩ := ground_part d₀.space h l
    obtain ⟨U,u,w,a,c⟩ := expand_base d₀.space h d₀.ordinal r i lbl.2.2.1 lbl.2.1
    have s := (contains d₀ hi hn ht hy K _).mp p
    have gm := ground_inputs d₀ hi lbl hn ht hy k
    exact ⟨U,u,w,c,fun _ _ _ j => a (b _ (gm _ (bundled.mp j)) (s.1 j))⟩
  obtain ⟨U,u,w,_,c⟩ := expand_base d₀.space h d₀.ordinal (k := 0) rfl
    (base_index d₀.space h) lbl.2.2.1 lbl.2.1
  exact ⟨U,u,w,c,fun G g => (ex ⟨G,g⟩).elim⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
