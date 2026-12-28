import IU1772PlacementBridge
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (d₁ : Iteration P n t e R B₀ V Γ)
include d₁
theorem transported {im : i ∈ M} {G : Set (Prefix.stage d₁ im).Conditions} (q : a ∈ X) :
    (∃ r ∈ G, pair a r.val ∈ pull M X (Prefix.stage d₁ im).carrier H) ↔
      ∃ p ∈ baseFilter P (Prefix.stage d₁ im) G, pair a p.val ∈ H := by
  constructor
  · rintro ⟨r,k,l⟩
    obtain ⟨p,hp,f,_,eq⟩ := mem_prod.mp (bounded d₁ r.property)
    rw [eq] at l
    exact ⟨⟨_,hp⟩,⟨r,k,_,eq⟩,(split_iff.mp (rel_pair.mp l).2.2).2.2⟩
  rintro ⟨p,⟨r,k,f,eq⟩,l⟩
  have m := bounded d₁ r.property
  rw [eq] at m
  refine ⟨r,k,rel_pair.mpr ⟨q,r.property,?_⟩⟩
  rw [eq]
  exact split_iff.mpr ⟨P.down P.carrier_mem p.property,
    d₁.space.down (short_ground d₁) (pair_mem_prod.mp m).2,l⟩

omit d₁ in
theorem host_read (W : Space M) (B : GroundZF M) (P Q : InternalForcing M)
    (ht : t ∈ M) (hn : n ∈ M)
    (d : Iteration (together W P Q) n t e R B₀ V Γ)
    (ie : i ∈ e) (N : Code P)
    (eq : let C := (Prefix.stage d (W.down d.em ie)).carrier
      wire M (prod t t) C R i = pull M (prod t t) C
        (lifted W P Q n t (heights P B ht N))) :
    let A := together W P Q
    let C := Prefix.stage d (W.down d.em ie)
    ∃ U H : Code C, ReadsTable C (wire M (prod t t) C.carrier R i) U ∧
      ReadsTable C (pull M (prod t t) C.carrier (host M t A.carrier)) H ∧
      ∀ G : Set C.Conditions, Generic C G →
        let Ga := baseFilter A C G
        let Gp := front W P Q Ga
        Generic A Ga ∧ Generic P Gp ∧
        (∀ a ∈ prod t t, a ∈ H.get G ↔ ∃ p ∈ Ga, HostBit M a p.val) ∧
        ∀ x ∈ t, ∀ z ∈ t, (∃ p ∈ G, One M C.carrier C.orderCode
          (wire M (prod t t) C.carrier R i) t p.val (image x z)) ↔
          x ∈ z ∧ ∃ s ∈ t, Index M n t x s ∧ TraceAt (extension P Gp) t (N.get Gp) s z := by
  intro A C
  have tt := W.prod ht ht
  have m := wire_mem W tt C.carrier_mem d.rm (W.down d.em ie)
  obtain ⟨U,u⟩ := reify C B tt m rel_sub
  obtain ⟨H,l⟩ := reify C B tt (pull_mem W tt C.carrier_mem (host_mem W ht A.carrier_mem)) rel_sub
  obtain ⟨v,s,r⟩ := heights_read P B ht N
  obtain ⟨X,Y,xx,yy,q⟩ := lifted_names W P Q B hn ht v s
  refine ⟨U,H,u,l,?_⟩
  intro G g Ga Gp
  have a := base_generic d (fun _ => d.ord.1 _ ie _) (d.ord.sub ie) g
  have p := front_generic W P Q a
  refine ⟨a,p,?_,?_⟩
  · intro b hb
    rw [l g,transported d hb]
    exact exists_congr fun w => and_congr_right fun _ =>
      rel_pair.trans ((and_iff_right hb).trans (and_iff_right w.property))
  intro x hx z hz
  have k := pair_mem_prod.mpr ⟨hx,hz⟩
  rw [image_read W ht hx hz g m u,u g,eq,transported d k,← yy a,q a _ hx _ hz]
  refine (and_iff_right_of_imp And.left).trans (and_congr_right fun _ => ?_)
  exact exists_congr fun s => and_congr_right fun j =>
    and_congr_right fun _ => (xx p _).trans (r _ p _ j _ hz)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Placement
end
