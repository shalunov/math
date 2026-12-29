import RR.ModelInsertion
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart IU8114.Finite
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {X : Real M} {a b : N M} {p q : Fn M}

/-- The ordinary program compiler hides the concrete code behind
existence. Here the index itself is needed as an internal output. -/
theorem fixed_comp (h : Implements X a p) (g : Implements X b q) :
    Implements X (Finite.comp a b) (fun i => p (q i)) := by
  intro i y
  constructor
  · rintro ⟨t,v,u⟩
    obtain ⟨m,r,d⟩ := (rule_comp _ _ _ _ _ _).mp (v _ _ _ u)
    exact (congrArg p (g.read v r)).trans (h.read v d)
  rintro rfl
  obtain ⟨t,v,r⟩ := g.gives i
  obtain ⟨s,u,d⟩ := h.gives (q i)
  obtain ⟨_,w,j,k⟩ := merge v u
  exact Finite.insert w ((rule_comp _ _ _ _ _ _).mpr ⟨_,j _ _ _ r,k _ _ _ d⟩)

def plug (e : N M) := Finite.pair (Finite.const e) (Finite.arg M)

theorem plug_spec (X : Real M) (e : N M) : Implements X (plug e) (cp e) := by
  intro i y
  constructor
  · rintro ⟨t,v,u⟩
    obtain ⟨m,r,n,d,s⟩ := (rule_pair _ _ _ _ _ _).mp (v _ _ _ u)
    have z := (rule_const _ _ _ _ _).mp (v _ _ _ r)
    have h := (rule_arg _ _ _ _).mp (v _ _ _ d)
    rw [s,z,h]
  rintro rfl
  obtain ⟨t,u,r⟩ := Finite.insert (Finite.empty X) ((rule_const X 0 e i e).mpr rfl)
  obtain ⟨s,v,b⟩ := Finite.insert u ((rule_arg X t i i).mpr rfl)
  obtain ⟨_,w,j,k⟩ := merge u v
  exact Finite.insert w ((rule_pair _ _ _ _ _ _).mpr ⟨_,j _ _ _ r,_,k _ _ _ b,rfl⟩)

def adjust (a b e : N M) := cp (Finite.comp a (plug e)) (Finite.comp b (plug e))

theorem adjustPC (a b : N M) : Computes (Null M) (adjust a b) := by
  have c : Computes (Null M) Finite.const := (kon _).pair (ident.pair (kon _))
  have v : Computes (Null M) plug := (kon _).pair (c.pair (kon _))
  exact ((kon _).pair ((kon a).pair (v.pair (kon _)))).pair
    ((kon _).pair ((kon b).pair (v.pair (kon _))))

/-- Specialize the first output argument of any fixed listing.
No evidence or oracle is consulted in the specialization. -/
theorem specialize (P : Op M) :
    ∃ s, Computes (Null M) s ∧
      ∀ e X i, Hits (indexed (s e)) X i ↔ Hits P X (cp e i) := by
  have u := (ident.left.pair ident.right.left).pair (ident (o:=Null M)).right.right
  obtain ⟨a,h⟩ := Finite.compile (X:=blank M) (P.test.pre u)
  obtain ⟨b,v⟩ := Finite.compile (X:=blank M) (P.asks.ap u)
  refine ⟨adjust a b,adjustPC a b,fun e X i => ?_⟩
  have d := fixed_comp h (plug_spec (blank M) e)
  have t := fixed_comp v (plug_spec (blank M) e)
  unfold Implements at d t
  rw [indexed_iff]
  simp only [adjust,lo_cp,hi_cp,d,t,zero_test]
  exact ⟨fun ⟨w,_,v,rfl,t⟩ => ⟨w,v,t⟩,fun ⟨w,v,t⟩ => ⟨w,_,v,rfl,t⟩⟩

def universal (M : Model.{u}) : Op M where
  live z := (indexed (lo (lo z))).live (cp (hi (lo z)) (hi z))
  need z := (indexed (lo (lo z))).need (cp (hi (lo z)) (hi z))
  test := by
    simp only [indexed,lo_cp,hi_cp]
    have a := ident (o:=Null M) |>.left.right.pair ident.right.left
    have b := ident (o:=Null M) |>.right.right
    exact ((Finite.verifiedPC (blank M) b.right.left).both
      (Finite.rowPC b.right.left ident.left.left.left a (kon 0))).both
        ((Finite.verifiedPC (blank M) b.right.right).both
          (Finite.rowPC b.right.right ident.left.left.right a b.left))
  asks := by simp only [indexed,hi_cp]; exact ident.right.right.left

theorem universal_iff (X : Real M) (e i : N M) :
    Hits (universal M) X (cp e i) ↔ Hits (indexed e) X i := by
  simp only [Hits,Fires,universal,lo_cp,hi_cp]

end RR.Internal.Representation
