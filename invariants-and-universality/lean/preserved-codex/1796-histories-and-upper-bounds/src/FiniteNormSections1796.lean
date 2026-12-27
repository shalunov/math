import AllNormGuests1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w P a Z i x y : M.obj}

theorem Records.rows (r : Records M Q R f g w P a Z) (h : M.mem i Z) :
    ∃ J : GroupCode M, ∃ b, i = diagram J b ∧ M.sub J.carrier M.K := by
  obtain ⟨J,τ,d,rfl,n⟩ := (r _).mp h
  exact ⟨J,_,rfl,n.1⟩

theorem Records.parts (G : GroupCode M) (r : Records M Q R f g w P a Z)
    (h : M.mem (diagram G i) Z) :
    ∃ σ d, i = M.ordered σ d ∧ Accepted G Q R f g w P a σ d := by
  obtain ⟨J,τ,b,v,n⟩ := (r _).mp h
  obtain ⟨rfl,l⟩ := same_diagram G v
  exact ⟨_,_,l,n⟩

theorem Records.sections (r : Records M Q R f g w P a Z) :
    ∃ X, Sections M M.K Z X := by
  obtain ⟨A,c⟩ := M.map_space Z M.K
  obtain ⟨X,t⟩ := M.cut A (M.env M.omega)
    (fun s => ∃ B n, M.mem n (s 1) ∧ M.Equinum B n ∧
      ∀ i y, M.atPair (s 0) i y → Point M i y ∧ (¬M.mem i B → Default M i y))
    (by unfold Point Default Components; sets16410)
  refine ⟨X,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨u,B,n,l,j,k⟩ := (t _).mp hx
    have m := (c _).mp u
    exact ⟨m,fun J b h => (point_iff J).mp (k _ _ (m.2 _ h).2).1,
      B,⟨n,l,j⟩,fun J b h no => (default_iff J).mp ((k _ _ (m.2 _ h).2).2 no)⟩
  rintro ⟨m,y,B,⟨n,l,j⟩,k⟩
  refine (t _).mpr ⟨(c _).mpr m,B,n,l,j,?_⟩
  intro z b h
  change M.atPair x z b at h
  have v := (pair_domain m h).1
  obtain ⟨J,u,rfl,_⟩ := r.rows v
  rw [← map_at m h]
  exact ⟨(point_iff J).mpr (y _ _ v),fun no => (default_iff J).mpr (k _ _ v no)⟩

theorem Records.ext (r : Records M Q R f g w P a Z) (s : Sections M M.K Z X)
    (hx : M.mem x X) (hy : M.mem y X)
    (v : ∀ (J : GroupCode M) b, M.mem (diagram J b) Z →
      M.app x (diagram J b) = M.app y (diagram J b)) : x = y := by
  apply M.map_ext ((s _).mp hx).1 ((s _).mp hy).1
  intro z hz
  obtain ⟨J,b,rfl,_⟩ := r.rows hz
  exact v _ _ hz

theorem Records.assemble {B H : M.obj} {pred : M.obj → M.obj → Prop}
    (r : Records M Q R f g w P a Z) (s : Sections M M.K Z X)
    (t : M.Rel Z M.K H pred) (b : FiniteSet M B)
    (v : ∀ (J : GroupCode M) d, M.mem (diagram J d) Z →
      ∃ x, M.mem x J.carrier ∧ (¬M.mem (diagram J d) B → x = J.id) ∧ pred (diagram J d) x) :
    ∃ y, M.mem y X ∧ ∀ i z, M.atPair y i z → pred i z := by
  have rel : ∃ H', M.Rel Z M.K H' (fun i x => pred i x ∧ Point M i x ∧
      (¬M.mem i B → Default M i x)) := by
    obtain ⟨H',k⟩ := M.relate Z M.K (push H (M.env B)) (fun u =>
      M.atPair (u 2) (u 0) (u 1) ∧ Point M (u 0) (u 1) ∧
        (¬M.mem (u 0) (u 3) → Default M (u 0) (u 1))) (by unfold Point Default Components; sets16410)
    exact ⟨H',k.1,fun i x hi hx => (k.2 _ _ hi hx).trans (and_congr (t.2 _ _ hi hx) Iff.rfl)⟩
  obtain ⟨_,k⟩ := rel
  obtain ⟨y,m,h⟩ := ZFCModel.select k (fun i hi => by
    obtain ⟨J,d,rfl,sub⟩ := r.rows hi
    obtain ⟨x,hx,a',j⟩ := v _ _ hi
    exact ⟨x,sub _ hx,j,(point_iff J).mpr hx,fun no => (default_iff J).mpr (a' no)⟩)
  refine ⟨y,(s _).mpr ⟨m,fun J d u => (point_iff J).mp (h _ u).2.1,
    B,b,fun J d u no => (default_iff J).mp ((h _ u).2.2 no)⟩,?_⟩
  intro i z u
  rw [← map_at m u]
  exact (h _ (pair_domain m u).1).1

end IU1796.History
