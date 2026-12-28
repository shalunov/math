import NativeOrderSize1634

/-! A uniform small ground decision table for the restriction of any
quotient set to a checked ground set. This applies in particular to
arbitrary candidate hosts, without any definability assumption on them. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj} {o k A B Y C T : V.obj}

def Separated (P : Poset V) (t u : V.obj) :=
  π₀ V t = π₀ V u → ¬ Compatible P (π₁ V t) (π₁ V u)

theorem separatedDP (c : Coded V P) : Bin V (Separated P) := by
  unfold Separated Compatible
  apply DP.imp (DP.eq (fieldDF V false (DF.here _).up) (fieldDF V false (DF.here _)))
  apply DP.neg
  apply DP.some
  exact (refinesDP c (DF.here _) (fieldDF V true (DF.here _).up.up)).both
    (refinesDP c (DF.here _) (fieldDF V true (DF.here _).up))

theorem anti_table (cc : Chain P k) (i : V.InfiniteCard k) (a : V.AtMost A k)
    (d : ∀ q, V.mem q C ↔ P.valid q) (m : V.Product A C Y) (s : V.sub T Y)
    (sep : ∀ t u, V.mem t T → V.mem u T → t ≠ u → Separated P t u) :
    V.AtMost T k := by
  obtain ⟨R,r⟩ := V.defineRel A T (fun x t => ∃ q, t = V.ordered x q) (by slots1634)
  apply cover_bound (r:=R) i a
  · intro t ht
    obtain ⟨x,q,hx,_,e⟩ := (m _).mp (s _ ht)
    exact ⟨x,hx,(r.2 _ _ hx ht).mpr ⟨_,e⟩⟩
  intro x hx D j
  obtain ⟨U,u⟩ := V.defineSet C (fun q => V.atPair T x q) (by slots1634)
  have h : Anti P U := by
    refine ⟨fun _ l => (d _).mp ((u _).mp l).1,?_⟩
    intro p q hp hq b
    by_contra ne
    have f := sep _ _ ((u _).mp hp).2 ((u _).mp hq).2
      (fun e => ne (ordered_inj (M:=V) e).2)
    simp only [Separated,π₀_pair,π₁_pair] at f
    exact f trivial b
  apply IU16410.ZFCModel.trans _ (cc U h)
  obtain ⟨W,w⟩ := V.defineRel D U (fun t y => t = V.ordered x y) (by slots1634)
  apply disjoint_codes w
  · intro t ht
    obtain ⟨l,g⟩ := (j _).mp ht
    obtain ⟨q,rfl⟩ := (r.2 _ _ hx l).mp g
    obtain ⟨_,_,_,b,e⟩ := (m _).mp (s _ l)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    exact ⟨_,(u _).mpr ⟨b,l⟩,rfl⟩
  · exact fun _ _ _ _ _ _ e f => e.trans f.symm

theorem nice_table (c : Coded V P) (cc : Chain P k) (i : V.InfiniteCard k) (a : V.AtMost A k)
    (d : ∀ q, V.mem q C ↔ P.valid q) (m : V.Product A C Y)
    (g : Generic P G) (o : V.obj) (f : g.Domain) :
    ∃ T, V.sub T Y ∧ V.AtMost T k ∧ ∀ x, V.mem x A →
      (g.mem (inc g o x) f ↔ ∃ q ∈ G, V.atPair T x q) := by
  obtain ⟨u,rfl⟩ := (readback g).2.1 f
  obtain ⟨L,l⟩ := V.defineSet Y (fun t => InName P (π₁ V t) (canon V o (π₀ V t)) u)
    (inNameDP c (fieldDF V true (DF.input _))
      (canonDF o (fieldDF V false (DF.input _))) (DF.const _ u))
  obtain ⟨T,s,b,r⟩ := maximal L (separatedDP c)
    (fun _ _ _ _ h e y => h e.symm y.symm)
  have sub : V.sub T Y := fun _ h => ((l _).mp (s _ h)).1
  refine ⟨T,sub,anti_table cc i a d m sub b,?_⟩
  intro x hx
  have hit (p) (hp : P.valid p) (v : InName P p (canon V o x) u) :
      ∃ q, V.atPair T x q ∧ Compatible P p q := by
    by_contra no
    have t : V.mem (V.ordered x p) L :=
      (l _).mpr ⟨(m _).mpr ⟨_,_,hx,(d _).mpr hp,rfl⟩,by rw [π₀_pair,π₁_pair]; exact v⟩
    apply no
    refine ⟨p,r _ t ?_,_,self hp,self hp⟩
    intro y hy
    obtain ⟨a,z,_,_,rfl⟩ := (m _).mp (sub _ hy)
    simp only [Separated,π₀_pair,π₁_pair]
    rintro rfl j
    exact no ⟨_,hy,j⟩
  constructor
  · rintro ⟨p,hp,u⟩
    obtain ⟨z,hz,q,t,e⟩ := g.meet_below hp
      (ground_decides c g (R:=Hit P T x)
        (hitDP c (DF.const _ T) (DF.const _ x) (DF.input _))) (by
          intro y l
          obtain ⟨q,b,z,t,r⟩ := hit _ l.1 (InName.mono u l)
          exact ⟨z,t,q,b,r⟩)
    exact ⟨q,g.weaker _ hz _ e,t⟩
  · rintro ⟨q,hq,z⟩
    have f := ((l _).mp (s _ z)).2
    rw [π₁_pair,π₀_pair] at f
    exact ⟨q,hq,f⟩

theorem chain_power (c : Coded V P) (cc : Chain P k) (ik : V.InfiniteCard k)
    (i : V.InfiniteCard B) (l : V.AtMost k B) (a : V.AtMost A k)
    (p : V.Equinum (V.power k) B) (b : OrderSize P B)
    (g : Generic P G) (h : o ∈ G) (z : (carrier c g o).ZFC) :
    (carrier c g o).AtMost ((carrier c g o).power (inc g o A)) (inc g o B) := by
  obtain ⟨C,d,n⟩ := b
  obtain ⟨Y,m⟩ := V.cartesian A C
  obtain ⟨S,e,t⟩ := small_universe ik i p (product_low m i (IU16410.ZFCModel.trans a l) n)
  apply bank_bound c g h z t
  intro f _
  obtain ⟨T,u,k,r⟩ := nice_table c cc ik a d m g o f
  exact ⟨T,(e _).mpr ⟨u,k⟩,r⟩

theorem Lock.plain_upper {v : Scale V} {D : Orders v} (a : D.Choices) :
    let W := carrier D.ground_codes.plain a.minimal.full (V.ordered V.empty (base V))
    W.AtMost (W.power W.omegaOne) (inc a.minimal.full (V.ordered V.empty (base V)) v.c) :=
  chain_power _ (plain_chain D).2 (inf_two V) (higher (inf_two V) v.third.1)
    (sub_bound (v.third.1.1.1.1 _ v.third.1.2.1))
    (sub_bound (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1)) v.third.2
    (plain_size D) _ a.top₀ (plain_scale a).1
end
end IU1634.Native
