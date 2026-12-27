import IU225NativeIncidence
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

/-- Unpack emptiness as a test on the actual two degree representatives. -/
theorem blank_iff (A B : ListCode M) (F : M.obj) (q : N M) :
    Blank A B F q ↔ Full (Observe A B F (fun a b =>
      ∃ y, InRow B q y ∧ ∀ i, A.Pos i → ∀ x z : Real M,
        get a i = degree x → get b y = degree z → ¬ TLe x z)) := by
  constructor
  · intro k
    apply k.mono
    intro r u a v b w
    obtain ⟨y,hy,e⟩ := u a v b w
    refine ⟨y,hy,fun i hi x z p t le => M.empty_spec i.v ?_⟩
    rw [← e]
    exact (roots_spec _ _ _ _).mpr ⟨hi,x,p,by rw [t]; exact under_degree.mpr le⟩
  intro k
  apply k.mono
  intro r u a v b w
  obtain ⟨y,hy,e⟩ := u a v b w
  refine ⟨y,hy,M.ext _ _ fun z => ⟨fun hz => ?_,fun h => (M.empty_spec _ h).elim⟩⟩
  let i : N M := ⟨z,roots_sub A a _ _ hz⟩
  obtain ⟨hi,x,p,k⟩ := (roots_spec A a (get b y) i).mp hz
  obtain ⟨t,f⟩ := w.1 _ hy.1
  exact (e i hi x t p f (k t f)).elim

/-- For each actual RK map the only possible exception to extraction
is a specific target block with a rootless output almost surely. -/
theorem match_or_blank (ad : AD M) (f : Arrow A B F) (p : Pushes A B F) :
    (∃ U d, Match A B U d) ∨ ∃ q, Has B.dom q ∧ Blank A B F q := by
  apply or_iff_not_imp_right.mpr
  intro bad
  obtain ⟨H,h⟩ := positive_table ad f (fun q hq b => bad ⟨q,hq,b⟩)
  obtain ⟨U,_,d,w⟩ := Data.marked ⟨f,p,h⟩ (nativeTwoReals ad)
  exact ⟨U,d,Avoid.finish w⟩

/-- Every degree of an actual decoded tuple dominates one of its input
entries. This holds throughout the orbit, before taking any fair event. -/
theorem decoding_covers {U : M.obj} (m : Match A B U d)
    (k : ∀ a b, Rows A a → Decodes B U d a b →
      read M F (orbitOf A a) = orbitOf B b)
    (v : Rows A a) (w : Image A B F a b) (y : N M) (hy : B.Pos y) :
    ∃ i, Has (roots A a (get b y)) i := by
  obtain ⟨c,g⟩ := decode m v
  obtain ⟨σ,e,z⟩ := align_of_eq w.1 (w.2.symm.trans (k _ _ v g))
  obtain ⟨i,hi,bnd⟩ := m.onto _ (e.maps y hy)
  obtain ⟨x,hx⟩ := v i (m.sub i hi)
  obtain ⟨t,ht,o⟩ := g _ (e.maps y hy)
  refine ⟨i,(roots_spec _ _ _ _).mpr ⟨m.sub _ hi,x,hx,?_⟩⟩
  rw [z y hy,ht,under_degree]
  exact o.1.2 i ⟨hi,bnd⟩ x hx

/-- An unconditional AD equivalence with the explicit exceptional
block test retained on the witness. -/
theorem covered_iff (ad : AD M) (A B : ListCode M) :
    (∃ F, Arrow A B F ∧ Pushes A B F ∧ ∀ q, Has B.dom q → ¬ Blank A B F q) ↔
      ∃ w, Weights A B w := by
  constructor
  · rintro ⟨F,f,p,o⟩
    obtain ⟨_,_,m⟩ := (match_or_blank ad f p).resolve_right
      fun ⟨q,hq,b⟩ => o q hq b
    exact m.extract
  rintro ⟨w,h⟩
  obtain ⟨_,_,m⟩ := h.allocate
  obtain ⟨F,f,k⟩ := receiver m
  refine ⟨F,f,m.pushes (transport A B) k,fun q _ b => ?_⟩
  obtain ⟨a,c,v,l,y,hy,e⟩ := takeSample f b
  obtain ⟨i,hi⟩ := decoding_covers m k v l y hy.1
  rw [e] at hi
  exact M.empty_spec _ hi

/-- Empty target and source rosters require no support hypothesis. -/
theorem empty_roster (ad : AD M) (A B : ListCode M)
    (h : (∀ p, ¬Has A.dom p) ∨ (∀ q, ¬Has B.dom q)) :
    RKImage A B ↔ ∃ w, Weights A B w := by
  refine ⟨?_,fun ⟨w,v⟩ => sufficient (transport A B) w v⟩
  rintro ⟨F,f,p⟩
  apply (covered_iff ad A B).mp
  refine ⟨_,f,p,fun q hq _ => ?_⟩
  have e := h.resolve_right (fun u => u q hq)
  obtain ⟨a,b,v,t,_⟩ := takeSample (P:=fun _ _ => True) f
    ((always M).mono (fun _ _ _ _ _ _ => trivial))
  obtain ⟨x,hx⟩ := t.1 _ (B.start hq)
  obtain ⟨r,k⟩ := inhabit (forbid p q x)
  obtain ⟨a',w⟩ := draw_exists A r
  have z : Align A a' a := ⟨id,perm_id A,fun _ hi => (e _ hi.2.1).elim⟩
  exact k _ w b ⟨t.1,by rw [z.eq,t.2]⟩ _ ⟨B.start hq,lo_cp q 0⟩ hx

end IU225.Necessity
