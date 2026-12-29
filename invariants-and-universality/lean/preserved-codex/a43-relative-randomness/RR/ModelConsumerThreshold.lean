import RR.ModelOptimalCover
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {P Q G H : Real M → Prop} {U V : Real M} {n m k b a t : N M}

def VisibleMass (U : Real M) (m k b : N M) (Q : Real M → Prop) :=
  ∃ n A, Region M A ∧ Local n A ∧ (∀ r, A r → stage U 0 m r ∧ Q r) ∧
    stretch b n ≤ plus (stretch (size A n) k) (pow n)

theorem visible_mono (s : VisibleMass U m k b Q) (p : ∀ r, Q r → G r) :
    VisibleMass U m k b G := by
  obtain ⟨n,A,a,l,g,z⟩ := s
  exact ⟨n,A,a,l,fun r y => ⟨(g r y).1,p r (g r y).2⟩,z⟩

theorem visible_cover (h : Envelope P U k b m) (p : Region M Q) (o : Overt Q)
    (v : ∀ r, P r → Q r) :
    VisibleMass U m k b Q := by
  obtain ⟨W,w,t⟩ := shrink U 0 m p o
  obtain ⟨i,a⟩ := h.minimal W (fun r e => (t _).mpr ⟨h.covers _ e,v _ e⟩)
  let n := plus m i
  let A := fun r => stage W 0 n r ∧ stage U 0 m r
  have l : m ≤ n := leP _ _
  have R : Region M A := fun r => (stageR _ _ _ r).and (stageR _ _ _ r)
  have L : Local n A := fun a b y g =>
    ⟨stageL _ _ _ a b y g.1,stageL _ _ _ a b (y.mono l) g.2⟩
  refine ⟨n,A,R,L,fun r g => ⟨g.2,((t _).mp (stage_open _ g.1)).2⟩,?_⟩
  have y := gap_size h.cap h.stage (self_under U) l
  have s := union_count (hit_count W 0 n) (size_card R n) (size_card (gapR U U m n) n)
    (slice_local R n) (slice_local (gapR _ _ _ _) n) (by
      rintro _ ⟨r,rfl,g⟩
      by_cases e : stage U 0 m r
      · exact .inl ⟨r,rfl,g,e⟩
      exact .inr ⟨r,rfl,(w n r g).2,e⟩)
  apply ll (reaches_later a (leQ _ _))
  apply ll (stretch_mono _ s)
  rw [stretch_add]
  exact monoR _ y

theorem visible_later (r : Region M G) (l : Local n G)
    (p : stretch b n ≤ plus (stretch (size G n) k) (pow n)) (a : n ≤ t) :
    stretch b t ≤ plus (stretch (size G t) k) (pow t) := by
  obtain ⟨d,rfl⟩ := apart a
  have q := stretch_mono d p
  rw [stretch_add,stretch_swap (size _ _),← size_scale r l,← stretch_assoc b,
    pow,← stretch_assoc 1] at q
  exact q

theorem overlap (p : Region M G) (q : Region M H) (l : Local n G) (u : Local n H)
    (a : ∀ r, G r → stage U 0 n r) (v : ∀ r, H r → stage U 0 n r) :
    plus (size G n) (size H n) ≤
      plus (charge U 0 n) (size (fun r => G r ∧ H r) n) := by
  let J := fun r => G r ∧ ¬H r
  have j : Region M J := fun x => (p x).and (q x).neg
  have e : Local n J := fun x y h t => ⟨l x y h t.1,u.neg x y h t.2⟩
  have c : Region M (fun r => G r ∧ H r) := fun x => (p x).and (q x)
  have y : size G n = plus (size J n) (size (fun r => G r ∧ H r) n) := by
    apply size_add j c e (fun _ h k => h.2 k.2)
    exact fun r => ⟨fun g => if h : H r then .inr ⟨g,h⟩ else .inl ⟨g,h⟩,
      fun h => h.elim And.left And.left⟩
  have z : size (fun r => J r ∨ H r) n = plus (size J n) (size H n) :=
    size_add j q e (fun _ h k => h.2 k) (fun _ => Iff.rfl)
  rw [y,add_assoc,comm (size (fun r => G r ∧ H r) n),← add_assoc,← z]
  exact monoL _ (size_mono (fun x => (j x).or (q x)) (stageR _ _ _) _
    (fun x h => h.elim (fun g => a x g.1) (v x)))

theorem visible_exclusive (h : Envelope P U k b m) (p : VisibleMass U m k b G)
    (q : VisibleMass U m k b H) (e : ∀ r, P r → G r → H r → False) :
    False := by
  obtain ⟨i,A,a,l,u,x⟩ := p
  obtain ⟨j,B,c,t,v,y⟩ := q
  let n := plus m (plus i j)
  have d : m ≤ n := leP _ _
  have g : i ≤ n := ll (leP _ _) (leQ _ _)
  have w : j ≤ n := ll (leQ _ _) (leQ _ _)
  have s := sum_mono (visible_later a l x g) (visible_later c t y w)
  have z := overlap a c (l.upward g) (t.upward w) (U:=U)
    (fun r k => stage_mono d r (u r k).1) (fun r k => stage_mono d r (v r k).1)
  have hole := cheap_hole h (Q:=fun r => A r ∧ B r) (n:=n) (fun r => (a r).and (c r))
    (fun r j b h => ⟨l r j (b.mono g) h.1,t r j (b.mono w) h.2⟩)
    (fun r j => (u r j.1).1) (fun r p j => e r p (u r j.1).2 (v r j.2).2)
  have cap : stretch (charge U 0 n) k ≤ stretch (S b) n :=
    (total _ _).resolve_right (fun t => h.cap ⟨n,.inr t⟩)
  have j₀ := stretch_mono k z
  rw [stretch_add,stretch_add] at j₀
  rw [add_swap] at s
  have r := ll s (monoL _ (ll j₀ (sum_mono cap hole)))
  have y₀ : S b = plus b 1 := by rw [show (1:N M) = S 0 from rfl,ps,p0]
  rw [y₀,pow,← stretch_add (1:N M) 1,← stretch_add (plus b 1),← stretch_add,
    ← stretch_add] at r
  have b₀ := cancel_stretch r
  rw [add_assoc b,add_assoc b] at b₀
  have u₀ := drop_add b₀
  simp only [show (1:N M) = S 0 from rfl,ps,p0] at u₀
  exact nlt u₀ (Sle.mp h.big)

end RR.Internal.Representation
