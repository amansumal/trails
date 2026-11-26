// Permits and tickets needed for specific trails, beyond the park entrance pass.
// Each entry belongs to one park (its id in parks.json) and flags trail segments whose name matches `trails` AND that lie within
// `radiusKm` of `near` (so a "Ridge Trail" elsewhere isn't flagged).

export const PERMITS = [
  {
    id: "old-rag",
    park: "shenandoah",   // which park in parks.json this applies to
    name: "Old Rag day-use ticket",
    // Saddle, Ridge and Ridge Access trails (names as they may appear in OpenStreetMap)
    trails: /^(old rag )?(ridge|saddle|ridge access)( trail)?$/i,
    near: [-78.3149, 38.5519],   // Old Rag summit
    radiusKm: 4,
    months: [3, 4, 5, 6, 7, 8, 9, 10, 11],   // March 1 - November 30
    season: "March 1 – November 30",
    note: "Every hiker needs a $2 ticket, bought online in advance, plus a park entrance pass. Tickets aren't sold at the trailhead, and there's very little cell signal there.",
    url: "https://www.recreation.gov/ticket/10088450/ticket/10088451",
    source: "https://www.nps.gov/shen/planyourvisit/faqs-oldrag.htm",
  },
];
