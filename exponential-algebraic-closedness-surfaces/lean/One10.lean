module
public import Parent10
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path
variable {W : Set (Point 1)} {R : Point 1 → Prop}
    {f : (Coord 1 → ℂ) → ℂ}

theorem row_one {r : Row 1} (hr : r ≠ 0) : r 0 ≠ 0 := by
  intro h
  exact hr (funext fun i => (congrArg r (Subsingleton.elim i 0)).trans h)

theorem dom_one (hd : AddDim W 1) : Dominant W Prod.fst := by
  obtain ⟨⟨s,hs⟩,_⟩ := hd
  intro g hg hz
  exact hs g hg fun p hp => by
    change g (fun i => p.1 (s i)) = 0
    rw [show (fun i => p.1 (s i)) = p.1 from funext fun i => congrArg p.1 (Subsingleton.elim _ _)]
    exact hz p hp

theorem rot_one (hd : AddDim W 1) : Rotund W := by
  intro k hk hle A hA
  obtain rfl : k = 1 := by omega
  refine ⟨⟨Sum.inl,Sum.inl_injective⟩,?_⟩
  intro g hg hz t
  obtain ⟨u,rfl⟩ := hA t
  have h : Poly (fun x => g (addMap A x)) := by
    apply hg.comp
    intro i
    simpa [lin,addMap] using (Poly.c ((A i 0):ℂ)).mul (Poly.x (0 : Fin 1))
  exact dom_one hd _ h hz u

theorem add_moves (hd : AddDim W 1) (r : Row 1) (hr : r ≠ 0) (c : ℂ) :
    ∃ p ∈ W, lin r p.1 ≠ c := by
  by_contra! h
  have he : ∀ t : Vec 1, ((r 0 : ℂ) * t 0 - c) = 0 :=
    dom_one hd _ (((Poly.c _).mul (Poly.x 0)).sub (Poly.c _)) fun p hp =>
      sub_eq_zero.mpr (by simpa [lin] using h p hp)
  have hz := he 0
  have ho := he 1
  simp at hz ho
  exact row_one hr (by exact_mod_cast (show (r 0 : ℂ) = 0 by simp_all))

theorem int_fiber {m : ℤ} (hm : m ≠ 0) (c : ℂ) : {t : ℂ | t^m = c}.Finite := by
  have hn : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  suffices ∃ d : ℂ, ∀ t : ℂ, t^m = c → t^m.natAbs = d by
    obtain ⟨d,hd⟩ := this
    by_contra hi
    have he := (UP.x.pow m.natAbs).ext_on (UP.c d) hi fun t ht => hd t ht
    have h0 := he 0
    have h1 := he 1
    rw [zero_pow hn] at h0
    rw [one_pow] at h1
    exact zero_ne_one (h0.trans h1.symm)
  cases m with
  | ofNat n => exact ⟨c,fun t ht => by simpa using ht⟩
  | negSucc n => exact ⟨c⁻¹,fun t ht => by rw [← ht]; simp⟩

theorem fixed_y (hi : Irred W) (hd : AddDim W 1) (hf : ¬ Free W) :
    ∃ b : ℂ, ∀ p ∈ W, p.2 0 = b := by
  classical
  by_contra! h
  apply hf
  intro r hr c
  refine ⟨add_moves hd r hr c,?_⟩
  have fin := int_fiber (row_one hr) c
  obtain ⟨p,hp,hh⟩ := avoid_finite hi (fun b x => x (.inr 0) - b)
    (fun b => (Poly.x _).sub (Poly.c b))
    (fun b => by obtain ⟨p,hp,hb⟩ := h b; exact ⟨p,hp,sub_ne_zero.mpr hb⟩) fin.toFinset
  exact ⟨p,hp,fun he => hh (p.2 0) (fin.mem_toFinset.mpr (by
    change p.2 0 ^ r 0 = c
    simpa [chi] using he)) (sub_self _)⟩

theorem finite_graph {E : Set (Point 1)} (hd : ¬AtLeast E coords 1) :
    {x : Vec 1 | graph x ∈ E}.Finite := by
  let U := {x : Vec 1 | graph x ∈ E}
  have hin : Function.Injective (fun x : Vec 1 => x 0) := by
    intro x y he
    funext i
    rwa [Subsingleton.elim i 0]
  by_contra hu
  have hi := Set.Infinite.image hin.injOn (show U.Infinite from hu)
  apply hd
  refine ⟨⟨Sum.inl,Sum.inl_injective⟩,?_⟩
  intro g hg hz t
  have h := (hg.path (fun u _ => u) (fun _ => UP.x)).ext_on (UP.c 0) hi (by
    rintro _ ⟨x,hx,rfl⟩
    change g (fun _ => x 0) = 0
    rw [show (fun _ : Fin 1 => x 0) = x from funext fun i => congrArg x (Subsingleton.elim _ _)]
    exact hz (graph x) hx)
  rw [show t = fun _ => t 0 by funext j; rw [Subsingleton.elim j 0]]
  exact h _

theorem infinite_graph (hc : ClosedG W) (hi : Irred W) (hF : Fold W) (hd : AddDim W 1) :
    {x : Vec 1 | graph x ∈ W}.Infinite := by
  classical
  by_cases hf : Free W
  · have h := curve_model ⟨hc,hi,hf,rot_one hd⟩ hF hd
    obtain ⟨k,A,v,X,t,c,t₁,conn,⟨L⟩⟩ := h
    obtain ⟨M,δ,_,hp,hb⟩ := L.boxes
    intro hfin
    obtain ⟨B,hB,s,hs,he⟩ := hb ((hfin.toFinset.card + 1 : ℝ)/δ)
    have le : s.card ≤ hfin.toFinset.card := Finset.card_le_card fun x hx =>
      hfin.mem_toFinset.mpr (he x hx).2.1
    have lh := (div_le_iff₀ hp).mp hB
    linarith [show (s.card : ℝ) ≤ (hfin.toFinset.card : ℝ) by exact_mod_cast le]
  obtain ⟨b,hb⟩ := fixed_y hi hd hf
  have eq (p) (hp : p ∈ W) : p.2 = fun _ => b :=
    funext fun i => (congrArg p.2 (Subsingleton.elim i 0)).trans (hb p hp)
  obtain ⟨p,hp⟩ := hi.1
  have bn : b ≠ 0 := (hb p hp) ▸ hc.1 p hp 0
  let x : ℤ → Vec 1 := fun k _ => Complex.log b + k * turn
  have inj : Function.Injective x := by
    intro k l he
    have he' : Complex.log b + k * turn = Complex.log b + l * turn := congrFun he 0
    exact Int.cast_injective (α := ℂ) (mul_right_cancel₀ turn_ne (add_left_cancel he'))
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨k,rfl⟩
  have e : expo (x k) = fun _ => b := by
    funext i
    exact (Complex.exp_periodic.int_mul k (Complex.log b)).trans (Complex.exp_log bn)
  apply hc.2 _ (expo_torus _)
  intro g hg hz
  let w : Vec 1 → Point 1 := fun u => (u,fun _ => b)
  have hw : Poly (fun u => g (coords (w u))) := by
    apply hg.comp
    rintro (i|i)
    · exact Poly.x i
    exact Poly.c b
  have he := dom_one hd _ hw (fun q hq => by
    change g (coords (q.1,fun _ => b)) = 0
    rw [← eq q hq]
    exact hz q hq) (x k)
  change g (coords (x k,expo (x k))) = 0
  rw [e]
  exact he

/-- Includes the constant-character case at lines 692–697. -/
theorem one_request (hc : ClosedG W) (hi : Irred W) (hF : Fold W) (hd : AddDim W 1)
    (hp : Principal W R f) : Served W R := by
  by_contra hn
  apply with_generic hi
  intro K _ _ _ q hq
  have h := finite_graph (exceptional_drop hc hF hq hp).2
  exact infinite_graph hc hi hF hd (h.subset fun x hx => ⟨hx,(excluded_all hp hn x hx).2⟩)
end EAC.ResultI.Count.HP.Path
end
