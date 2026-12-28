import IU13BStreamPrefix

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

theorem continuous (s : Stream M r) (a : M.mem j M.omega)
    (m : ExtensionMap M M.omega (C M) r j H)
    (top : ∀ U, M.mem U T ↔ CantorOpen M U) : Continuous M (C M) T H := by
  refine ⟨m.1,?_⟩
  intro U h
  obtain ⟨D,d⟩ := M.cut (C M) (push H (M.env U))
    (fun z => ∃ y, M.atPair (z 1) (z 0) y ∧ M.mem y (z 2)) (by int16410)
  change ∀ x, M.mem x D ↔ M.mem x (C M) ∧ ∃ y, M.atPair H x y ∧ M.mem y U at d
  have e : Pre M (C M) H U D := by
    intro x
    rw [d]
    refine and_congr_right fun hx => ⟨?_,fun g => ⟨_,(m.1.2 _ hx).2,g⟩⟩
    rintro ⟨y,u,v⟩
    rwa [map_at m.1 u]
  refine ⟨D,(top _).mpr ⟨fun _ v => ((e _).mp v).1,?_⟩,e⟩
  intro x hx
  obtain ⟨mx,hv⟩ := (e _).mp hx
  obtain ⟨n,hn,t⟩ := ((top _).mp h).2 _ hv
  obtain ⟨k,hk,p⟩ := prefix_bound s a _ hn
  refine ⟨k,hk,?_⟩
  intro y hy u
  refine (e _).mpr ⟨hy,t _ (m.1.2 _ hy).1 ?_⟩
  intro i hi
  rw [m.2 x _ (m.1.2 _ mx).2 i,m.2 y _ (m.1.2 _ hy).2 i,p _ _ u _ hi]

def FixedFrom (M : ZFCModel.{0}) (o c r j x y : M.obj) :=
  ∀ n, M.mem n o → ¬M.mem n j → ∀ v, Out M o c r n x v → MatchesWord M v y n

def Coherent (M : ZFCModel.{0}) (o c r j x : M.obj) :=
  ∀ n l, M.mem n o → M.mem l o → ¬M.mem n j → ¬M.mem l n →
    ∀ v w, Out M o c r n x v → Out M o c r l x w → MatchesWord M v w n

theorem dCoherent (M : ZFCModel.{0}) (o c r j x : ℕ) :
    M.D (fun v => Coherent M (v o) (v c) (v r) (v j) (v x)) := by
  unfold Coherent MatchesWord
  repeat first | apply dOut | apply ZFCModel.D.atom | apply ZFCModel.D.iff |
    apply ZFCModel.D.every | apply ZFCModel.D.neg | apply ZFCModel.D.imp

theorem sub_of_not (a : M.mem n M.omega) (b : M.mem l M.omega) (u : ¬M.mem l n) :
    M.sub n l := by
  rcases M.omega_ord.2.2 _ _ a b with e|e|e
  · subst l
    exact fun _ h => h
  · exact M.omega_ord.2.1 _ b _ e
  exact (u e).elim

theorem coherent (hj : M.mem j M.omega) (a : FixedFrom M M.omega (C M) r j x y) :
    Coherent M M.omega (C M) r j x := by
  intro n l hn hl q u v w f g i hi
  have d := sub_of_not hn hl u
  have e : ¬M.mem l j := by
    intro t
    rcases M.omega_ord.2.2 _ _ hn hl with eq|lt|lt
    · exact q (eq.symm ▸ t)
    · exact q (M.omega_ord.2.1 _ hj _ t _ lt)
    exact u lt
  exact (a _ hn q v f i hi).trans (a _ hl e w g i (d _ hi)).symm

theorem fixed_map (s : Stream M r) (a : M.mem j M.omega)
    (m : ExtensionMap M M.omega (C M) r j H)
    (hx : real M x) (hy : real M y) (g : FixedFrom M M.omega (C M) r j x y) :
    M.atPair H x y := by
  have e (i) : M.mem i (M.app H x) ↔ M.mem i y := by
    rw [m.2 _ _ (m.1.2 _ hx).2]
    by_cases v : M.mem i M.omega
    · obtain ⟨n,t,hn,u,b⟩ := sample a v
      obtain ⟨k,hk,z⟩ := s _ hn
      obtain ⟨_,f,_⟩ := term_total z hk x
      rw [and_iff_right v,evaluate s t hn f,g _ hn b _ f _ u]
    exact iff_of_false (fun t => v t.1) fun t => v ((M.laws.power_spec _ _).mp hy i t)
  rw [← M.laws.ext _ _ e]
  exact (m.1.2 _ hx).2

end IU13B.ModelBT.Wadge.Rank.Successor
