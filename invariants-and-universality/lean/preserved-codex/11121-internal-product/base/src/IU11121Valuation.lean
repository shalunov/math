import IU11121Carrier

/-! A valuation graph inside the quotient for every ground domain.
A single condition from the actual filter suffices to mark ordered
pairs. No top element or recursive truth oracle is required. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}
open IU16410.CohenRealization.BinaryNames (childBound childBound_has)
variable (A : Presentation R) {G : Set V.obj} (g : Generic R G)


theorem raw_pair {p : V.obj} (hp : p ∈ G) (x y : V.obj) :
    g.name (rawPairName V p x y) = (target A g).pair (g.name x) (g.name y) := by
  apply extensional A g
  intro z
  apply (g.members _ _).trans
  apply Iff.trans _ ((ops A g).pair_spec _ _ _).symm
  constructor
  · rintro ⟨w,q,_,e,rfl⟩
    rcases (V.laws.pair_spec _ _ _).mp e with a|b
    · exact .inl (congrArg g.name (ordered_inj (M := V) a).1)
    · exact .inr (congrArg g.name (ordered_inj (M := V) b).1)
  · rintro (rfl|rfl)
    · exact ⟨x,p,hp,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨y,p,hp,(V.laws.pair_spec _ _ _).mpr (.inr rfl),rfl⟩

theorem raw_ordered {p : V.obj} (hp : p ∈ G) (x y : V.obj) :
    g.name (rawOrderedName V p x y) = (target A g).ordered (g.name x) (g.name y) := by
  unfold rawOrderedName Sets.ordered Sets.singleton
  rw [raw_pair A g hp,raw_pair A g hp,raw_pair A g hp]

/-- Code of a graph row, using all certified labels for its first field. -/
def Evaluation (V : ZFCModel.{0}) : GroundRelation V :=
  fun s x z => ∃ u, Checked V (s 0) x u ∧ z = rawOrderedName V (s 1) u x

theorem dEvaluation (V : ZFCModel.{0}) : InternallyCodedRelation V (Evaluation V) := by
  have rp (z p x y : ℕ) : V.D (fun s => s z = rawPairName V (s p) (s x) (s y)) := by
    have h : V.D (fun s => ∃ a b, a = V.ordered (s x) (s p) ∧
        b = V.ordered (s y) (s p) ∧ s z = V.pair a b) := by int16410
    exact h.congr fun _ => ⟨fun ⟨_,_,rfl,rfl,e⟩ => e,fun e => ⟨_,_,rfl,rfl,e⟩⟩
  intro ι i j
  unfold Evaluation
  apply D.some
  apply D.both (dChecked V (ι 0+1) (i+1) 0)
  have f : V.D (fun s => ∃ a b, a = rawPairName V (s (ι 1+1)) (s 0) (s 0) ∧
      b = rawPairName V (s (ι 1+1)) (s 0) (s (i+1)) ∧ s (j+1) = rawPairName V (s (ι 1+1)) a b) := by
    apply D.some
    apply D.some
    exact (rp 1 (ι 1+3) 2 2).both ((rp 0 (ι 1+3) 2 (i+3)).both (rp (j+3) (ι 1+3) 1 0))
  exact f.congr fun _ => ⟨fun ⟨_,_,rfl,rfl,e⟩ => e,fun e => ⟨_,_,rfl,rfl,e⟩⟩

theorem graph_image (H : V.obj) :
    ∃ v, ∀ z, g.mem z v ↔ ∃ x, V.mem x H ∧ z = (target A g).ordered (check A g x) (g.name x) := by
  obtain ⟨p,hp⟩ := g.nonempty
  let e := push A.carrier (V.env p)
  obtain ⟨W,hW⟩ := ground_internal_witness_bound (ground_transitive_cover V) (dEvaluation V) e H
  have d : V.D (fun s => ∃ x, V.mem x (s 1) ∧ Evaluation V (fun i => s (i+2)) x (s 0)) := by
    apply D.some
    exact (D.atom V 0 2).both (dEvaluation V (fun i => i+3) 0 1)
  obtain ⟨T,t⟩ := V.cut W (push H e) _ d
  have rows (z : V.obj) : V.mem z T ↔ V.mem z W ∧ ∃ x, V.mem x H ∧ Evaluation V e x z := t z
  obtain ⟨v,hv⟩ := image A g T
  refine ⟨v,fun z => (hv z).trans ?_⟩
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨_,x,hx,u,c,rfl⟩ := (rows r).mp hr
    exact ⟨x,hx,by rw [check_eq A g c]; exact raw_ordered A g hp u x⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,cu⟩ := labels_total V A.carrier x
    obtain ⟨z,hz,w,c,eq⟩ := hW x hx ⟨_,u,cu,rfl⟩
    exact ⟨z,(rows _).mpr ⟨hz,x,hx,w,c,eq⟩,by rw [eq,check_eq A g c]; exact raw_ordered A g hp w x⟩

theorem evaluation_map (H : V.obj) :
    ∃ v r, (target A g).Map v (check A g H) r ∧
      ∀ x, V.mem x H → (target A g).app v (check A g x) = g.name x := by
  obtain ⟨v,hv⟩ := graph_image A g H
  obtain ⟨r,hr⟩ := image A g H
  have link (x : V.obj) (m : V.mem x H) : (target A g).atPair v (check A g x) (g.name x) :=
    (hv _).mpr ⟨x,m,rfl⟩
  have graph : Weak.Graph (target A g) (check A g H) r v := by
    constructor
    · intro z hz
      obtain ⟨x,m,e⟩ := (hv _).mp hz
      exact ⟨check A g x,g.name x,(old_iff A g _ _).mpr m,(hr _).mpr ⟨_,m,rfl⟩,e⟩
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := (old_members A g H u).mp hu
      refine ⟨_,link x hx,?_⟩
      intro w m
      obtain ⟨y,_,eq⟩ := (hv _).mp m
      obtain ⟨e,f⟩ := (ops A g).ordered_injective eq
      obtain rfl := check_injective A g e
      exact f
  exact ⟨v,r,graph.toMap (ops A g),fun x hx => graph.app_eq (ops A g) (link x hx)⟩

noncomputable def filterObj := (generic_object A g).choose

theorem filter_mem (z : g.Domain) : g.mem z (filterObj A g) ↔ ∃ p ∈ G, check A g p = z :=
  (generic_object A g).choose_spec z

theorem literal_val (a : V.obj) :
    (target A g).Val (filterObj A g) (check A g a) (g.name a) := by
  obtain ⟨H,t,m⟩ := ground_transitive_cover V a
  obtain ⟨v,r,f,eval⟩ := evaluation_map A g H
  refine ⟨check A g H,v,r,old_trans A g t,(old_iff A g _ _).mpr m,f,eval a m,?_⟩
  intro σ e y
  obtain ⟨s,hs,rfl⟩ := (old_members A g _ _).mp e
  rw [eval _ hs]
  apply (g.members y s).trans
  constructor
  · rintro ⟨w,p,hp,wp,rfl⟩
    have wh := trans_child (R := R) (p := p) (x := w) t hs ⟨p,self (g.valid _ hp),wp⟩
    exact ⟨check A g w,check A g p,(old_iff A g _ _).mpr wh,(filter_mem A g _).mpr ⟨_,hp,rfl⟩,
      (old_edge A g _ _ _).mpr wp,eval _ wh⟩
  · rintro ⟨u,p,hu,hp,e,h⟩
    obtain ⟨w,wh,rfl⟩ := (old_members A g _ _).mp hu
    obtain ⟨q,hq,rfl⟩ := (filter_mem A g _).mp hp
    exact ⟨w,q,hq,(old_edge A g _ _ _).mp e,(eval w wh).symm.trans h⟩

theorem generated (y : (target A g).obj) :
    ∃ a, (target A g).Val (filterObj A g) (check A g a) y := by
  obtain ⟨a,rfl⟩ := as_name g y
  exact ⟨a,literal_val A g a⟩

end IU11121.Extension
