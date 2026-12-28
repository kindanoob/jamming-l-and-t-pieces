import Jam.Regions
/-!
# From an accepted certificate to "this layout leaves no free place"
-/
namespace Jam

/-- The placement `Q` fits and shares no cell with a placement in `L`. -/
def freeClauses (p q b : Form) (zone : List Clause) (L : List (Place Form)) (Q : Place Form) :
    List Clause :=
  zone ++ [[fitsForms p q b Q]] ++ L.flatMap fun P => missClauses p q b P Q

theorem free_sound {p q b : Form} {zone : List Clause} {L : List (Place Form)} {Q : Place Form}
    (vs : List Int) (h : (∀ c ∈ freeClauses p q b zone L Q, Holds (1 :: vs) c) → False)
    (hz : ∀ c ∈ zone, Holds (1 :: vs) c)
    (hf : Fits (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b) (evPlace (1 :: vs) Q)) :
    ∃ P ∈ L.map (evPlace (1 :: vs)),
      Hits (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b) P (evPlace (1 :: vs) Q) := by
  refine Classical.byContradiction fun hn => ?_
  refine h ?_
  intro c hc
  unfold freeClauses at hc
  rcases List.mem_append.1 hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc
    · exact hz c hc
    · rw [List.mem_singleton.1 hc]
      exact ⟨_, List.mem_cons_self, fits_forms hf⟩
  · obtain ⟨P, hP, hc⟩ := List.mem_flatMap.1 hc
    exact miss_holds (fun hh => hn ⟨_, List.mem_map.2 ⟨P, hP, rfl⟩, hh⟩) c hc

end Jam
