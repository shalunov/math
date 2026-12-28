import LoomCodeCuts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment

theorem encode_test (g : V.Map f B V.omega) (i : V.InjOn f B)
    (a : Encode V V.empty B f q x) (m : V.mem z B) :
    StemCode.Probe V V.empty q z ↔ V.mem (V.app f z) x := by
  rw [a]
  refine ⟨fun t => ⟨_,m,(g.2 _ m).2,t⟩,?_⟩
  rintro ⟨y,b,d,t⟩
  exact (i _ _ b m (map_at g d)) ▸ t

theorem local_book (o : Operations V U) (c : CountOps V U) (k : CodeCuts V U)
    (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (q : V.mem Q U) (v : ValidStems W S) (s : V.mem S U) :
    ∃ π j, V.mem π U ∧ V.mem j U ∧ Book V Q π j ∧ V.Map j Q X := by
  obtain ⟨I,i,p⟩ := o.product o.omega o.omega
  obtain ⟨_,π,l,m,d⟩ := c.2.1 _ _ _ c.1 c.1 i p
  obtain ⟨_,t,_⟩ := words V
  obtain ⟨B,⟨b,f,h,g,u⟩,z⟩ := probe_bank o c (local_stems o c v s) t
  obtain ⟨j,y,e⟩ := k.2.1 _ _ _ _ q r.space b h
  obtain ⟨a,j₀⟩ := e.map (by
    intro x n
    obtain ⟨A,α,β⟩ := k.1 _ _ _ b h ((w _).mp n).1
    have code : Encode V V.empty B f x A := by
      intro n
      refine (β n).trans ⟨And.right,fun t => ⟨?_,t⟩⟩
      obtain ⟨_,_,e,_⟩ := t
      exact (pair_domain g e).2
    have real := (V.laws.power_spec _ _).mpr (fun _ e => ((β _).mp e).1)
    exact ⟨_,(r.points _).mpr ⟨α,real⟩,code,fun _ _ t =>
      V.laws.ext _ _ (fun i => (t i).trans (code i).symm)⟩)
  refine ⟨π,j,l,y,⟨⟨I,p,m,d⟩,⟨a.1,fun _ n => ⟨((r.points _).mp (a.2 _ n).1).2,
    (a.2 _ n).2⟩⟩,?_⟩,a⟩
  intro x y h₀ h₁ eq
  obtain ⟨s,J,s₀,rfl⟩ := split_stock W ((w _).mp h₀).2
  obtain ⟨t',K,t₀,rfl⟩ := split_stock W ((w _).mp h₁).2
  apply distinguish s₀ t₀ v t z
  intro i n
  rw [encode_test g u (j₀ _ h₀) n,encode_test g u (j₀ _ h₁) n,eq]

theorem written_here (k : CodeCuts V U) (r : FirstTrace.Roster V U X P)
    (p : V.mem π U) (j : V.mem f U) (b : Book V Q π f)
    (u : V.mem R U) (l : StemCode.Roster V B R) (s : V.sub B Q) (d₀ : Decoder V Q π f d) :
    ∃ x, V.mem x X ∧ Written V π f R x ∧ V.app d x = R ∧
      ∀ i q, V.mem i V.omega → V.mem q Q →
        (StemCode.Read V V.omega V.empty (C V) π f x i q ↔ V.atPair R i q) := by
  obtain ⟨x,t,h,a⟩ := k.2.2 _ _ _ p j u b.1
  exact ⟨_,(r.points _).mpr ⟨t,h⟩,a,recover_roster b d₀ s l h a,
    fun _ _ i q => read_entry b s l a i q⟩

end IU13B2.Dyadic.InternalTree.Loom
