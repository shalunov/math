import IU1772SuccessorEmbedding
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

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "Ψ" => enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e

include lbl B in
theorem scheduled_embeddings (h : Hyp M D L) (z : CollectionZF M) :
    ∃ B₀ ∈ M, Book.Scheduled e (books M D₁ t) B₀ ∧
      ∃ R ∈ M, ∃ Ω Γ, ∃ d : Iteration A₀ n t e R B₀ Ω Γ,
        let Q := Prefix.stage d d.em
        Fits M e Q.carrier ∧ (∀ a ∈ (A₀).carrier, pair a ∅ ∈ Q.carrier) ∧
        ClosedAt Q n ∧
        ∃ H U : Code Q, ReadsTable Q (pull M (prod t t) Q.carrier H₀) H ∧
          (∀ G : Set Q.Conditions, Generic Q G → U.get G = openGraph t (H.get G) ∧
            Simple t (U.get G)) ∧
          ∀ j (je : j ∈ e), ∀ K, pair j K ∈ B₀ →
            let C := Prefix.stage d (d₀.space.down d.em je)
            ∃ Ng A : Code Q, ReadsTable Q (guest M t C.carrier K) Ng ∧
              ∀ G : Set Q.Conditions, Generic Q G →
                let G₁ := Prefix.trace C Q G
                let Ga := baseFilter A₀ Q G
                Generic C G₁ ∧ baseFilter A₀ C G₁ = Ga ∧
                Simple t (openGraph t (Ng.get G)) ∧
                (∀ x ∈ t, ∀ y ∈ t, x ∈ y → (pair x y ∈ Ng.get G ↔
                  ∃ p ∈ G₁, pair (pair x y) p.val ∈ K)) ∧
                Relative.Induced (extension Q G) t (openGraph t (Ng.get G)) t (U.get G) (A.get G) := by
  have W := d₀.space
  obtain ⟨b,bm,bk,_,_,_,_,_,_,_,_,_,_,_,R,rm,Ω,Γ,d,f,m,cl,_,all⟩ :=
    signed_iteration d₀ hi lbl B hn ht hy h z
  obtain ⟨c,_,_,_,u,_⟩ := bank_size d₀ hi lbl hn ht hy h
  have ix := indexed_below W (c.index W) u.1 u.2
  obtain ⟨dn,rn,nt,_⟩ := d₀.true_labels hi lbl
  obtain ⟨_,_,ps⟩ := positions W h c.lower.idx rn dn hi c.upper.idx nt
  obtain ⟨H,s⟩ := host_name d B
  obtain ⟨U,k⟩ := open_name B ht H
  refine ⟨_,bm,bk,_,rm,Ω,Γ,d,f,m,cl e d.em d.ord (fun _ l => l),H,U,s,
    fun G g => ⟨k G g,?_⟩,?_⟩
  · rw [k G g]
    exact host_simple W P₀ hn ht hy d s g
  intro j je K ik C
  obtain ⟨N,_,_,eq,chain,_⟩ := all _ je _ ik
  have jm := W.down d.em je
  have idc := Indexed.sub W ix C.carrier_mem (bounded d (im := jm))
  have q := cl j jm (d.ord.sub je) (fun _ => d.ord.1 _ je _)
  exact embedded W P₀ hn ht hy d je ik B d₀.dom dn hi nt.2.1.1 ps idc q N eq
    (fun G g => (chain G g).2.2.2.2.2.2.2.2.1) s k

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
