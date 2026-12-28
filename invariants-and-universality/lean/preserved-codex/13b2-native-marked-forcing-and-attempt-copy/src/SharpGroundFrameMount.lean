import SharpGroundFrame
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {S : Set V.obj}

theorem sharp_check_binary_rel (M : Presentation O) (g : Generic O S)
    {D F L : V.obj}
    (r : V.Rel D D L (fun p q => ∃ c d a, p = V.ordered c a ∧ q = V.ordered d a ∧ V.atPair F c d))
    (p : ∀ x, V.mem x D → ∃ c a, x = V.ordered c a) :
    let E := extension M g
    let j := check M g
    E.Rel (j D) (j D) (j L) (fun p q => ∃ c d a,
      p = E.ordered c a ∧ q = E.ordered d a ∧ E.atPair (j F) c d) := by
  intro E j
  constructor
  · intro z hz
    obtain ⟨z₀,hz₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hz
    obtain ⟨x,y,hx,hy,rfl⟩ := r.1 _ hz₀
    exact ⟨j x,j y,(sharp_ground_membership M g _ _).mpr hx,
      (sharp_ground_membership M g _ _).mpr hy,sharp_check_ordered M g _ _⟩
  · intro x y hx hy
    obtain ⟨x₀,hx₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hx
    obtain ⟨y₀,hy₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hy
    constructor
    · intro h
      obtain ⟨c,d,a,e,f,r'⟩ := (r.2 _ _ hx₀ hy₀).mp ((old_edge M g _ _ _).mp h)
      exact ⟨j c,j d,j a,(congrArg j e).trans (sharp_check_ordered M g _ _),
        (congrArg j f).trans (sharp_check_ordered M g _ _),(old_edge M g _ _ _).mpr r'⟩
    · rintro ⟨c,d,a,e,f,r'⟩
      obtain ⟨c₀,a₀,e₀⟩ := p _ hx₀
      obtain ⟨d₀,b₀,f₀⟩ := p _ hy₀
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) ((sharp_check_ordered M g _ _).symm.trans ((congrArg j e₀).symm.trans e))
      obtain ⟨rfl,ab⟩ := ordered_inj (M := E) ((sharp_check_ordered M g _ _).symm.trans ((congrArg j f₀).symm.trans f))
      have ba := (extension_spec M g).2.1 ab
      exact (old_edge M g _ _ _).mpr ((r.2 _ _ hx₀ hy₀).mpr
        ⟨c₀,d₀,a₀,e₀,ba ▸ f₀,(old_edge M g _ _ _).mp r'⟩)

/-- The exact old marked valuation frame, including its genuine old
assignment carrier, embeds as a full valuation frame in the original
extension. In particular no ghost new quantifier witnesses are inserted. -/
noncomputable def sharp_check_frame (M : Presentation O) (g : Generic O S) {U Par : V.obj}
    (G : SharpTruthFrame V U Par) : SharpTruthFrame (extension M g) (check M g U) (check M g Par) := by
  let E := extension M g
  let j := check M g
  let pair := sharp_check_ordered M g
  let product := sharp_ground_product M g G.nodes
  have om : E.omega = j V.omega := rfl
  have pairMembers (p : V.obj) (hp : V.mem p G.D) :
      ∃ c a, p = V.ordered c a := by
    obtain ⟨c,a,_,_,e⟩ := (G.nodes _).mp hp
    exact ⟨c,a,e⟩
  let memIff (X x : V.obj) : E.mem (j x) (j X) ↔ V.mem x X :=
    sharp_ground_membership M g _ _
  refine {
    C := j G.C, E := j G.E, D := j G.D, Rank := j G.Rank,
    EL := j G.EL, ER := j G.ER, ML := j G.ML, MR := j G.MR, Mk := j G.Mk,
    Fl := j G.Fl, Fr := j G.Fr, Bdy := j G.Bdy,
    A := j G.A, L := j G.L, R := j G.R, Q := j G.Q, H := j G.H, S := j G.S,
    nodes := product
    env := ?_, closure := ?_,
    ranking := om.symm ▸ (sharp_original_map_iff M g _ _ _).mp G.ranking,
    children := sharp_check_rank_decreases M g G.ranking G.children,
    atomic := ?_, quant := ?_,
    left := sharp_check_binary_rel M g G.left pairMembers
    right := sharp_check_binary_rel M g G.right pairMembers
    body := ?_,
    truth := sharp_original_truth_table M g G.truth }
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := ((extension_spec M g).1 _ _).mp ha
    exact (sharp_original_map_iff M g _ _ _).mp (G.env _ hx)
  · intro a z ha hz
    obtain ⟨x,hx,rfl⟩ := ((extension_spec M g).1 _ _).mp ha
    obtain ⟨y,hy,rfl⟩ := ((extension_spec M g).1 _ _).mp hz
    obtain ⟨b,hb,v⟩ := G.closure _ _ hx hy
    exact ⟨j b,(memIff _ _).mpr hb,(sharp_ground_push_iff M g _ _ _).mpr v⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨x,hx,rfl⟩ := ((extension_spec M g).1 _ _).mp hp
      obtain ⟨dx,c,a,e,val⟩ := (G.atomic x).mp hx
      exact ⟨(memIff _ _).mpr dx,j c,j a,(congrArg j e).trans (pair _ _),
        (sharp_ground_atom_iff M g _ _ _ _ _ _ _ _).mpr val⟩
    · rintro ⟨dp,c,a,e,val⟩
      obtain ⟨p₀,hp₀,rfl⟩ := ((extension_spec M g).1 _ _).mp dp
      obtain ⟨c₀,a₀,s⟩ := pairMembers _ hp₀
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) ((pair _ _).symm.trans ((congrArg j s).symm.trans e))
      exact (memIff _ _).mpr ((G.atomic _).mpr
        ⟨hp₀,c₀,a₀,s,(sharp_ground_atom_iff M g _ _ _ _ _ _ _ _).mp val⟩)
  · intro p
    constructor
    · intro hp
      obtain ⟨x,hx,rfl⟩ := ((extension_spec M g).1 _ _).mp hp
      obtain ⟨dx,c,a,u,e,h⟩ := (G.quant x).mp hx
      exact ⟨(memIff _ _).mpr dx,j c,j a,j u,(congrArg j e).trans (pair _ _),
        (old_edge M g _ _ _).mpr h⟩
    · rintro ⟨dp,c,a,u,e,h⟩
      obtain ⟨p₀,hp₀,rfl⟩ := ((extension_spec M g).1 _ _).mp dp
      obtain ⟨c₀,a₀,s⟩ := pairMembers _ hp₀
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) ((pair _ _).symm.trans ((congrArg j s).symm.trans e))
      obtain ⟨u₀,h₀,rfl⟩ := sharp_old_edge_target M g _ _ _ h
      exact (memIff _ _).mpr ((G.quant _).mpr ⟨hp₀,c₀,a₀,u₀,s,h₀⟩)
  · intro p q hp hq
    obtain ⟨p₀,hp₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hp
    obtain ⟨q₀,hq₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hq
    constructor
    · intro h
      obtain ⟨c,d,a,b,x,f,eq,hf,hx,w⟩ :=
        (G.body _ _ hp₀ hq₀).mp ((old_edge M g _ _ _).mp h)
      exact ⟨j c,j d,j a,j b,j x,(congrArg j f).trans (pair _ _),
        (congrArg j eq).trans (pair _ _),(old_edge M g _ _ _).mpr hf,
        (memIff _ _).mpr hx,(sharp_ground_push_iff M g _ _ _).mpr w⟩
    · rintro ⟨c,d,a,b,x,ep,eq,hx,zu,w⟩
      obtain ⟨c₀,a₀,e⟩ := pairMembers _ hp₀
      obtain ⟨d₀,b₀,f⟩ := pairMembers _ hq₀
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) ((pair _ _).symm.trans ((congrArg j e).symm.trans ep))
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) ((pair _ _).symm.trans ((congrArg j f).symm.trans eq))
      obtain ⟨z₀,hz₀,rfl⟩ := ((extension_spec M g).1 _ _).mp zu
      exact (old_edge M g _ _ _).mpr ((G.body _ _ hp₀ hq₀).mpr
        ⟨c₀,d₀,a₀,b₀,z₀,e,f,(old_edge M g _ _ _).mp hx,hz₀,
          (sharp_ground_push_iff M g _ _ _).mp w⟩)

end IU13B2.Dyadic.InternalTree.Loom
