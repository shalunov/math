import B2InsideOutput
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

variable {A D c E n R₀ : V.obj} {N : SharpTruthFrame V U A}

variable {L : Lexicon V}

theorem bankGiven.columnInside (h : SharpActualInnerZF V I) (b : bankGiven V I p L A)
    (ip : I p) (u : I U) (e : I E) (r : definesColumn V I L A U E x) : I x := by
  obtain ⟨c,k,a,m,t⟩ := r
  have w := h.transitive _ _ b.codes.1 k
  have v := h.transitive _ _ e m
  obtain ⟨z,iz,q⟩ := (b.columnDef h 1 2 3 4 0).cut
    (s := IU16410.push U (IU16410.push E (IU16410.push c (V.env a)))) h ip u
      (inner_push (inner_push (inner_push (fun _ => v) w) e) u)
  have eq := V.laws.ext z x fun i => (q i).trans (t i).symm
  exact eq ▸ iz

theorem bankGiven.readOutput (h : SharpActualInnerZF V I) (b : bankGiven V I p L A)
    (ip : I p) (u : I U) (e : I E) (r : envStock V I U E) (t : sharpLiteralMarkedDef V A U W) :
    ∀ z, V.mem z W ↔ definesColumn V I L A U E z := by
  obtain ⟨D,N,Z,s,w,m,q⟩ := inner_columns h u A
  obtain ⟨_,_,unique⟩ := sharp_literal_marked_def_exists_unique V A U
  have eq := (unique _ t).trans (unique _ w).symm
  have a : subFrame N I L E := ⟨h,u,s.lexFit L,r,m⟩
  intro z
  rw [eq,q z]
  constructor
  · rintro ⟨c,cc,y,iy,k,f⟩
    have vc : V.mem c L.C := a.syntaxFit.1 ▸ cc
    have v := (r _).mpr ⟨iy,k⟩
    exact ⟨c,vc,y,v,fun x => (f _).trans (and_congr_right fun xu => (a.column b ip e vc v xu).symm)⟩
  rintro ⟨c,vc,y,v,f⟩
  obtain ⟨iy,k⟩ := (r y).mp v
  exact ⟨c,a.syntaxFit.1.symm ▸ vc,y,iy,k,fun x =>
    (f _).trans (and_congr_right fun xu => a.column b ip e vc v xu)⟩

theorem bankGiven.closed (h : SharpActualInnerZF V I) (b : bankGiven V I p L A)
    (ip : I p) : stepClosed V I A := by
  intro U W u r
  rcases r with ⟨_,rfl⟩|⟨_,t⟩
  · exact h.pair _ _ h.zero h.zero
  obtain ⟨E,e,q⟩ := b.environment h ip u
  obtain ⟨K,k,m⟩ := h.power U u
  obtain ⟨Z,z,w⟩ := (b.defines h 1 2 0).cut (s := IU16410.push U (V.env E)) h ip k
    (inner_push (fun _ => e) u)
  have eq : Z = W := by
    apply V.laws.ext
    intro x
    refine (w x).trans (Iff.trans ?_ (b.readOutput h ip u e q t x).symm)
    apply and_iff_right_of_imp
    intro dx
    have ix := b.columnInside h ip u e dx
    obtain ⟨_,_,_,_,v⟩ := dx
    exact (m x).mpr ⟨ix,fun i a => ((v i).mp a).1⟩
  exact eq ▸ z

end IU13B2.Dyadic.InternalTree.Loom
