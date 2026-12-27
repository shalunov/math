import IU881Price
/-! A code bit is locally certified on the first tape. A joint word
may be charged only if its first prefix still meets the selector piece. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO
variable {W C : Real M}

theorem unpack_word (b : Real M) (h : M.sub w l.v) :
    M.mem (M.ordered l.v w) (unpack b) ↔ M.mem (word l w).v b.v := by
  unfold unpack
  rw [mem_cut _ (by repeat' first | with_reducible apply wordN | fs881)]
  constructor
  · rintro ⟨_,m,t,e,u⟩
    obtain ⟨a,rfl⟩ := op_inj (M:=M) e
    obtain rfl := N.ext a
    exact u
  · exact fun a => ⟨in_cross l.ok ((M.power_spec _ _).mpr
      (fun _ z => Slots.nat_sub _ _ (h _ z))),l,w,rfl,a⟩

def signal (W C : Real M) (k n : N M) (X Y : M.obj) :=
  k ≤ n ∧ ∃ z : Real M, ¬ OpenAt W 0 z ∧ same n X z.v ∧
    ∃ (l : N M) (w : M.obj), l ≤ n ∧ extendsWord M Y w l ∧ stage C (cp k (word l w)) n z

theorem sameD (d : Num A i) (u : V A f) (v : V A g) :
    D A fun t => same (i t) (f t) (g t) := by unfold same; sets881

theorem signalD (W C : Real M) (k : N M) (d : Num A i) (u : V A f) (v : V A g) :
    D A fun t => signal W C k (i t) (f t) (g t) := by
  unfold signal
  repeat' first | with_reducible apply sameD | with_reducible apply openD |
    with_reducible apply extendsD | with_reducible apply stageD |
    with_reducible apply wordN | fs881

def announced (W C : Real M) (k : N M) :=
  cut M (cross M M.omega (M.power M.omega)) fun t =>
    ∃ (n : N M) (x y : M.obj), t = M.ordered (ev n).v (weave n x y) ∧
      signal W C k n x y

theorem announced_mem (W C : Real M) (k : N M) (t : M.obj) :
    M.mem t (announced W C k) ↔ M.mem t (cross M M.omega (M.power M.omega)) ∧
    ∃ (n : N M) (x y : M.obj), t = M.ordered (ev n).v (weave n x y) ∧
      signal W C k n x y := by
  apply mem_cut
  apply D.exN; apply D.ex; apply D.ex; apply D.and
  · apply V.eq (V.root _).up.up.up
    have u := Num.norm (V.last (base M)).up.up
    exact (u.add u).v.ord (weaveV u (V.last _).up (V.last _))
  · apply signalD <;> sets881

theorem signal_hit (x y : Real M) (t : signal W C k n x.v y.v) :
    hit M (announced W C k) (join x y).v (ev n) := by
  have s := weave_sub n x.v y.v
  refine ⟨_,(announced_mem _ _ _ _).mpr ⟨in_cross (ev n).ok
    ((M.power_spec _ _).mpr (fun _ a => Slots.nat_sub _ _ (s _ a))),
    n,x.v,y.v,rfl,t⟩,s,fun a ha => ?_⟩
  exact ((weave_join n x y) ⟨a,Slots.nat_sub _ a ha⟩ ha).symm

theorem piece_hit {p : Real M → Real M → Prop}
    (d : binaryD p) (r : Piece (requested M p) W C) (k : N M) (x y : Real M)
    (hx : ¬ OpenAt W 0 x) (hy : ¬ p x y) :
    ∃ m, hit M (announced W C k) (join x y).v m := by
  obtain ⟨b,u,e⟩ := r x hx
  obtain ⟨l,w,a,g⟩ := (((requested_at d _ _).mp u k).2 y hy)
  have openbit : OpenAt C (cp k (word l w)) x :=
    (e _).mp ((is_bit _ _).mp ((row_spec b k _).mp ((unpack_word _ g.1).mp a)))
  obtain ⟨j,t⟩ := (covered _ _ _).mp openbit
  let n := plus k (plus l j)
  refine ⟨ev n,signal_hit x y ⟨leP _ _,x,hx,fun _ _ => Iff.rfl,l,w,
    ll (leP _ _) (leQ _ _),g,stage_mono (ll (leQ _ _) (leQ _ _)) _ t⟩⟩

theorem signal_shift (u : same n X w) (v : same n Y t)
    (a : signal W C k n w t) : signal W C k n X Y := by
  obtain ⟨b,z,c,e,l,s,h,⟨g,d⟩,p⟩ := a
  refine ⟨b,z,c,u.chain e,l,s,h,⟨g,fun i hi => ?_⟩,p⟩
  exact ((v.mono h) ⟨i,Slots.nat_sub l i hi⟩ hi).trans (d _ hi)

theorem signal_at (e : seen M (announced W C k) (weave n X Y) (ev n)) :
    ∃ i, i ≤ n ∧ signal W C k i X Y := by
  obtain ⟨_,l,le,w,t,_,v⟩ := e
  obtain ⟨_,i,x,y,q,h⟩ := (announced_mem _ _ _ _).mp t
  obtain ⟨a,rfl⟩ := op_inj (M:=M) q
  obtain rfl := N.ext a
  have u : i ≤ n := (total _ _).resolve_right
    (fun t => nlt le (trans (next _) (evlt t)))
  refine ⟨i,u,signal_shift (fun j hj => ?_) (fun j hj => ?_) h⟩
  · rw [← weave_even (tll hj u) X Y,v _ (trans (next _) (evlt hj)),weave_even hj]
  · rw [← weave_odd (tll hj u) X Y,v _ (evlt hj),weave_odd hj]
end IU881.Freeze
